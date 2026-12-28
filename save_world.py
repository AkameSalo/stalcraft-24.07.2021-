"""Serve real chunks from the existing STALKER 1.7.10 save as protocol-8741 packets.

The save is read on demand (MCA -> zlib NBT -> original block arrays); nothing
in the save directory is modified. Target server chunk (0,0) is mapped onto
the save chunk containing level.dat SpawnX/SpawnZ, so the fork's fixed client
position near world (8.5, 65, 8.5) lands at the save's spawn.
"""
import collections
import gzip
import io
import os
import struct
import threading
import time
import zlib


class NBTError(Exception):
    pass


def _read_nbt_value(buf, off, tag):
    if tag == 1:
        return struct.unpack_from(">b", buf, off)[0], off + 1
    if tag == 2:
        return struct.unpack_from(">h", buf, off)[0], off + 2
    if tag == 3:
        return struct.unpack_from(">i", buf, off)[0], off + 4
    if tag == 4:
        return struct.unpack_from(">q", buf, off)[0], off + 8
    if tag == 5:
        return struct.unpack_from(">f", buf, off)[0], off + 4
    if tag == 6:
        return struct.unpack_from(">d", buf, off)[0], off + 8
    if tag == 7:
        n = struct.unpack_from(">i", buf, off)[0]
        return buf[off + 4:off + 4 + n], off + 4 + n
    if tag == 8:
        n = struct.unpack_from(">H", buf, off)[0]
        return buf[off + 2:off + 2 + n].decode("utf-8", "replace"), off + 2 + n
    if tag == 9:
        et = buf[off]
        n = struct.unpack_from(">i", buf, off + 1)[0]
        off += 5
        if n <= 0:
            return [], off
        arr = []
        # Fast paths for primitive arrays.
        fmts = {1: ("b", 1), 2: ("h", 2), 3: ("i", 4), 4: ("q", 8), 5: ("f", 4), 6: ("d", 8)}
        if et in fmts:
            f, sz = fmts[et]
            return list(struct.unpack_from(">%d%s" % (n, f), buf, off)), off + n * sz
        for _ in range(n):
            v, off = _read_nbt_value(buf, off, et)
            arr.append(v)
        return arr, off
    if tag == 10:
        d = {}
        while True:
            t = buf[off]
            off += 1
            if t == 0:
                return d, off
            n = struct.unpack_from(">H", buf, off)[0]
            off += 2
            name = buf[off:off + n].decode("utf-8", "replace")
            off += n
            val, off = _read_nbt_value(buf, off, t)
            d[name] = val
    if tag == 11:
        n = struct.unpack_from(">i", buf, off)[0]
        return buf[off + 4:off + 4 + n * 4], off + 4 + n * 4  # raw big-endian ints
    if tag == 12:
        n = struct.unpack_from(">i", buf, off)[0]
        return buf[off + 4:off + 4 + n * 8], off + 4 + n * 8
    raise NBTError("bad NBT tag %r at %d" % (tag, off))


def parse_nbt_root(buf, off=0):
    tag = buf[off]
    if tag != 10:
        raise NBTError("root is not compound")
    n = struct.unpack_from(">H", buf, off + 1)[0]
    off += 3 + n
    # Inline compound parser to avoid stripping the root name.
    d = {}
    while True:
        t = buf[off]
        off += 1
        if t == 0:
            return d
        n = struct.unpack_from(">H", buf, off)[0]
        off += 2
        name = buf[off:off + n].decode("utf-8", "replace")
        off += n
        v, off = _read_nbt_value(buf, off, t)
        d[name] = v


def read_level_dat(save_dir):
    with gzip.open(os.path.join(save_dir, "level.dat"), "rb") as f:
        return parse_nbt_root(f.read())["Data"]


class SaveWorld:
    def __init__(self, save_dir):
        self.save_dir = save_dir
        self.region_dir = os.path.join(save_dir, "region")
        self.level = read_level_dat(save_dir)
        # Self-teleport packets to entity 0 are ignored by this fork, so move the
        # world mapping instead. This source chunk is where the player asked to
        # spawn (old world coordinates ~278,*,185 under the previous mapping).
        # New world (8.5,*,8.5) is the same saved terrain at old (280.5,*,184.5).
        self.base_scx = -232
        self.base_scz = -19
        self.spawn = [8.5, 65.0, 8.5]
        self._headers = {}
        self._cache = collections.OrderedDict()
        self._cache_limit = 768
        self._lock = threading.RLock()
        self.stats = {"source_chunks_loaded": 0, "missing": 0, "cache_hits": 0}

    def source_chunk(self, cx, cz):
        return cx + self.base_scx, cz + self.base_scz

    def valid_chunk(self, cx, cz):
        """True when the corresponding source chunk exists in its region header."""
        scx, scz = self.source_chunk(cx, cz)
        rx, rz = scx >> 5, scz >> 5
        lx, lz = scx & 31, scz & 31
        path = os.path.join(self.region_dir, "r.%d.%d.mca" % (rx, rz))
        hdr = self._region_header(path)
        if len(hdr) < 4096:
            return False
        loc = struct.unpack_from(">I", hdr, (lx + lz * 32) * 4)[0]
        return loc != 0

    def _region_header(self, path):
        with self._lock:
            hdr = self._headers.get(path)
            if hdr is not None:
                return hdr
        try:
            with open(path, "rb") as f:
                hdr = f.read(4096)
        except FileNotFoundError:
            hdr = b""
        with self._lock:
            self._headers[path] = hdr
        return hdr

    def read_source_chunk(self, scx, scz):
        rx, rz = scx >> 5, scz >> 5
        lx, lz = scx & 31, scz & 31
        path = os.path.join(self.region_dir, "r.%d.%d.mca" % (rx, rz))
        hdr = self._region_header(path)
        if len(hdr) < 4096:
            return None
        idx = (lx + lz * 32) * 4
        location = struct.unpack_from(">I", hdr, idx)[0]
        if location == 0:
            return None
        sector = location >> 8
        try:
            with open(path, "rb") as f:
                f.seek(sector * 4096)
                size_b = f.read(5)
                if len(size_b) != 5:
                    return None
                length = struct.unpack_from(">I", size_b, 0)[0]
                ctype = size_b[4]
                if length < 1 or length > 64 * 1024 * 1024:
                    return None
                payload = f.read(length - 1)
        except OSError:
            return None
        try:
            if ctype == 1:
                raw = gzip.decompress(payload)
            elif ctype == 2:
                raw = zlib.decompress(payload)
            elif ctype == 3:
                raw = payload
            else:
                return None
            root = parse_nbt_root(raw)
            return root.get("Level", root)
        except Exception as e:
            return {"_parse_error": repr(e)}

    def build_chunk_8741(self, tcx, tcz):
        """Return a full S2C 6151 id=51 packet body built from the saved chunk."""
        key = (tcx, tcz)
        with self._lock:
            hit = self._cache.get(key)
            if hit is not None or key in self._cache:
                self._cache.move_to_end(key)
                self.stats["cache_hits"] += 1
                return hit
        scx, scz = self.source_chunk(tcx, tcz)
        level = self.read_source_chunk(scx, scz)
        if not level or "_parse_error" in level:
            body = None
        else:
            try:
                body = self._encode(level, tcx, tcz)
            except Exception as e:
                # A bad modded chunk should not kill the world connection.
                self.stats["last_error"] = repr(e)
                body = None
        with self._lock:
            self._cache[key] = body
            if len(self._cache) > self._cache_limit:
                self._cache.popitem(last=False)
        if body is not None:
            self.stats["source_chunks_loaded"] += 1
        else:
            self.stats["missing"] += 1
        return body

    @staticmethod
    def _encode(level, tcx, tcz):
        sections = sorted(level.get("Sections", []), key=lambda s: s.get("Y", 0))
        primary = 0
        addmask = 0
        sec_data = []
        add_data = {}
        zero_light = bytes(2048)
        for sec in sections:
            y = int(sec.get("Y", 0)) & 0xFF
            blocks = sec.get("Blocks")
            if blocks is None or not any(blocks):
                continue
            # Normalise modded IDs with Add nibble into high-array form.
            ids = blocks
            add = sec.get("Add")
            meta = sec.get("Data", zero_light)
            blocklight = sec.get("BlockLight", zero_light)
            skylight = sec.get("SkyLight", zero_light)
            if len(ids) != 4096 or len(meta) != 2048:
                continue
            if len(blocklight) != 2048:
                blocklight = zero_light
            if len(skylight) != 2048:
                skylight = zero_light
            # Saved spawn terrain has its grass top at y=65. The fork's local
            # player is pinned at y~65.6. Clear only the single block column
            # directly under (8.5,8.5) to grass at y=64; invisible as a plaza,
            # but enough for the player to stand on it without suffocating.
            if (tcx, tcz) == (0, 0) and y == 4:
                ids_b = bytearray(ids); meta_b = bytearray(meta)
                for lz in range(8, 9):
                    for lx in range(8, 9):
                        idx64 = lz * 16 + lx
                        ids_b[idx64] = 2                        # grass at y=64
                        meta_b[idx64 >> 1] &= (0xF0 if idx64 & 1 else 0x0F)
                        for yy in range(1, 16):                # air y=65..79
                            ids_b[yy * 256 + idx64] = 0
                ids = bytes(ids_b); meta = bytes(meta_b)
            primary |= 1 << y
            sec_data.append((y, ids, meta, blocklight, skylight))
            if add is not None and len(add) == 2048 and any(add):
                addmask |= 1 << y
                add_data[y] = add
        if primary == 0:
            return None
        # 1.7 full chunk: for every section: low IDs, metadata, blocklight, skylight
        parts = []
        for y, ids, meta, light, sky in sec_data:
            parts.extend((ids, meta, light, sky))
        # optional high-ID arrays follow all primary arrays, in section order
        for y, ids, meta, light, sky in sec_data:
            if addmask & (1 << y):
                parts.append(add_data[y])
        biomes = level.get("Biomes")
        if biomes is None or len(biomes) != 256:
            biomes = bytes([1]) * 256
        parts.append(biomes)
        data = b"".join(parts)
        comp = zlib.compress(data, 6)
        return (struct.pack(">iiBHH", tcx, tcz, 1, primary & 0xFFFF, addmask & 0xFFFF) +
                struct.pack(">i", len(comp)) + comp)


SAVE_DIR = r"C:\Users\yenx\Desktop\NothingCore-1.7.10\mcp908\jars\saves\S.T.A.L.K.E.R -  Shadow Of Chernobyl"


if __name__ == "__main__":
    w = SaveWorld(SAVE_DIR)
    print("save", os.path.basename(w.save_dir), "spawn source", w.level.get("SpawnX"), w.level.get("SpawnY"), w.level.get("SpawnZ"))
    print("source base chunk", w.base_scx, w.base_scz, "target spawn", w.spawn)
    scx, scz = w.source_chunk(0, 0)
    t = time.time()
    lv = w.read_source_chunk(scx, scz)
    print("source chunk", scx, scz, "parse %.2fs" % (time.time() - t), "keys", list(lv) if lv else None)
    if lv and "_parse_error" not in lv:
        print("sections", len(lv.get("Sections", [])), "biomes", len(lv.get("Biomes", b"")))
        for s in lv.get("Sections", []):
            print(" y", s.get("Y"), "blocks", len(s.get("Blocks", b"")), "meta", len(s.get("Data", b"")), "light", len(s.get("BlockLight", b"")), "sky", len(s.get("SkyLight", b"")), "add", len(s.get("Add", b"")) if "Add" in s else None, "nonzero ids", sum(1 for v in s.get("Blocks", b"") if v))
        # inspect spawn-relative column: source target spawn = world coord8.5,8.5 -> within source chunk?
        lx = int(w.spawn[0]) & 15; lz = int(w.spawn[2]) & 15
        print("target spawn local", lx, lz)
        for s in lv["Sections"]:
            blocks = s["Blocks"]; bx = lx + lz * 16
            col = [(s["Y"] * 16 + yy, blocks[yy * 256 + bx]) for yy in range(16) if blocks[yy * 256 + bx]]
            if col:
                print("  y", s["Y"], "solid", col)
    t = time.time(); body = w.build_chunk_8741(0, 0); print("built packet", len(body) if body else None, "in %.2fs" % (time.time() - t), w.stats)
    if body:
        cx, cz, full, pm, am, ln = struct.unpack_from(">iiBHH i", body, 0)
        raw = zlib.decompress(body[17:17 + ln]); print("header", cx, cz, full, hex(pm), hex(am), "compressed", ln, "raw", len(raw))
