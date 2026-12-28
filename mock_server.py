"""mock_server.py — наш тестовый сервер Stalcraft (Python).

Что уже умеет:
  * HTTP на 30036 и 33036: отвечает 200 с телом из response.json (как server_probe).
  * Бинарный протокол (Netty, кадры int32 length + payload):
      - id=1   (класс 80400) — login-пакет клиента (UUID, login, character, session, ...)
      - id=912 (класс 80500) — Redirect: String host, int port, String token
  После login-пакета отвечаем Redirect на наш же адрес (185.137.235.10:30036).

Запуск:  python mock_server.py
"""
import os
import socket
import struct
import sys
import threading
import time
import base64
import re
import hashlib
import zlib
import gzip
import math

# Real STALKER world from the user's 1.7.10 save (see save_world.py).
# Fallback: the approximate voxel map reconstructed from the PDA image.
try:
    from save_world import SaveWorld, SAVE_DIR
    MAP_WORLD = SaveWorld(SAVE_DIR)
except Exception as _map_import_error:
    try:
        from map_world import MAP_WORLD
    except Exception as _fallback_error:
        MAP_WORLD = None
        __import__("builtins").print("MAP WORLD IMPORT ERROR:", repr(_map_import_error), repr(_fallback_error), flush=True)

from cryptography.hazmat.primitives import serialization
from cryptography.hazmat.primitives.asymmetric import rsa
from cryptography.hazmat.primitives.asymmetric import padding as asym_padding
from cryptography.hazmat.primitives.ciphers import Cipher as _SymCipher
from cryptography.hazmat.primitives.ciphers import algorithms as _sym_alg
from cryptography.hazmat.primitives.ciphers import modes as _sym_modes
from cryptography.hazmat.primitives import padding as _sym_pad


# ---- file logger: всё, что печатаем, дублируем в mock_server.log ----
import builtins as _bi
_orig_print = _bi.print
_LOGFILE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "mock_server.log")
_TRACEFILE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "packet_trace.log")
def _print(*a, **k):
    _orig_print(*a, **k)
    try:
        with open(_LOGFILE, "a", encoding="utf-8") as f:
            f.write(" ".join(str(x) for x in a) + "\n")
    except Exception:
        pass
print = _print


def trace_packet(text):
    """Small clean log of interesting client packets (for diagnosing key actions)."""
    try:
        with open(_TRACEFILE, "a", encoding="utf-8") as f:
            f.write("[%s] %s\n" % (time.strftime("%H:%M:%S"), text))
    except Exception:
        pass

PORTS = (30036, 33036)
# 0 = survival, 1 = creative, 2 = adventure (JoinGame byte encoding of 8341).
# Can be overridden at runtime from in-game chat: /gm 0, /gm 1 or /gm 2.
GAMEMODE = int(os.environ.get("MOCK_GAMEMODE", "0"))

# Адрес, на который Redirect-ответом отправляем клиента (он же наш сервер).
REDIRECT_HOST = "185.137.235.10"
REDIRECT_PORT = 30036
BACKEND = {"conn": None}   # первое (375) соединение, где был 80400/80500
# Player inventory (window id 0) survives automatic reconnects during this server run.
_SHARED_INVENTORY = None


def build_chunk_8461(cx=0, cz=0, blocks=None):
    """Sparse block update (6151 id=52, class 8461).

    blocks: iterable of (local_x, world_y, local_z, block_id, meta).
    Each entry is two shorts: location (x<<12 | z<<8 | y) and state (id<<4 | meta).
    """
    if blocks is None:
        blocks = [(8, 64, 8, 1, 0)]
    data = b"".join(struct.pack(">HH", ((x & 15) << 12) | ((z & 15) << 8) | (y & 255),
                                ((bid & 0xFFF) << 4) | (meta & 15))
                    for x, y, z, bid, meta in blocks)
    return struct.pack(">iiH", cx, cz, len(blocks)) + struct.pack(">i", len(data)) + data


def build_ground_chunks():
    """A small 48x48 stone plaza around spawn (chunks -1..1) with coloured corner pillars."""
    out = []
    for cx in range(-1, 2):
        for cz in range(-1, 2):
            blocks = []
            for lx in range(16):
                for lz in range(16):
                    wx = cx * 16 + lx
                    wz = cz * 16 + lz
                    # checkerboard slab: stone (1) / cobblestone (4) in 4x4 groups
                    bid = 4 if ((wx // 4 + wz // 4) & 1) else 1
                    blocks.append((lx, 63, lz, bid, 0))
            out.append((cx, cz, blocks))
    return out


_GROUND_CHUNKS = build_ground_chunks()
# Four coloured markers at the corners of the central chunk (gold, diamond, red/lime wool).
_MARKERS = [(4, 64, 4, 41, 0), (12, 64, 12, 57, 0), (4, 64, 12, 35, 14), (12, 64, 4, 35, 5)]
for _cx, _cz, _blocks in _GROUND_CHUNKS:
    for _mx, _my, _mz, _bid, _meta in _MARKERS:
        if _cx == (_mx >> 4) and _cz == (_mz >> 4):
            _blocks.append((_mx & 15, _my, _mz & 15, _bid, _meta))


def build_chunk_8741(cx, cz):
    """Full terrain chunk, S2C 6151 id=51 class 8741 (the real chunk-bulk packet).

    Body: int cx, int cz, bool full, short primaryMask, short addMask, int compressedLen, zlib(data).
    Per section (16 high), in ascending section order:
      byte[4096] block IDs (index y*256 + z*16 + x)
      byte[2048] metadata nibbles
      byte[2048] block-light nibbles
      byte[2048] sky-light nibbles
    Then, for a full chunk, byte[256] biome IDs.
    """
    sections = {}
    for by in (3, 4):                    # y 48..63 (ground), y 64..79 (markers)
        base_y = by * 16
        ids = bytearray(4096)
        for lx, wy, lz, bid, meta in [b for c, z, blocks in _GROUND_CHUNKS if c == cx and z == cz for b in blocks]:
            if base_y <= wy < base_y + 16:
                try:
                    ids[(wy - base_y) * 256 + lz * 16 + lx] = bid & 0xFF
                except IndexError:
                    pass
        if any(ids):
            meta = bytearray(2048)               # all metadata 0
            blocklight = bytearray([0xFF]) * 2048
            skylight = bytearray([0xFF]) * 2048
            sections[by] = bytes(ids) + bytes(meta) + bytes(blocklight) + bytes(skylight)
    primary = 0
    for by in sections:
        primary |= 1 << by
    data = b"".join(sections[by] for by in sorted(sections)) + bytes([1]) * 256  # plains biome
    comp = zlib.compress(data, 9)
    return (struct.pack(">iiBHH", cx, cz, 1, primary, 0) +
            struct.pack(">i", len(comp)) + comp)


def build_teleport_9841(entity_id=0, x=8.5, y=68.0, z=8.5, yaw=0.0, pitch=90.0):
    """S2C entity teleport (6151 id=34, class 9841): id, x/y/z fixed-point (*32), yaw/pitch bytes."""
    def ang(a):
        v = int(round(a * 256.0 / 360.0)) & 0xFF
        return v if v < 128 else v - 256
    return (struct.pack(">iii", entity_id, int(x * 32.0), int(y * 32.0)) +
            struct.pack(">i", int(z * 32.0)) +
            struct.pack(">bb", ang(yaw), ang(pitch)))


def make_item_stack(item_id, count=1, meta=0):
    """Serialized non-null 1641 ItemStack (without the leading presence boolean).

    Client 534.break(1641, DataOutput): boolean present, then 1641.write:
      short itemId, int count, short meta, boolean hasTag, ...companions..., byte extraCount.
    Simple stacks have hasTag=false and extraCount=0 (both zero bytes).
    """
    return (struct.pack(">Hih", item_id & 0xFFFF, count, meta) +
            b"\x00" + b"\x00")


def make_null_item():
    """534.break(null, DataOutput) writes just a false presence flag."""
    return b"\x00"


def trim_packet_padding(raw):
    # The client's crypto layer leaves 0xFF alignment bytes after short packets.
    end = len(raw)
    while end and raw[end - 1] == 0xFF:
        end -= 1
    return raw[:end]


def build_join_game(gamemode=0):
    """S2C 6151 id=1 class 8541 (JoinGame).

    int entityId=0, string16="", byte flags (8341 code: 0 survival, 1 creative,
    2 adventure), int dimension=0, bytes new/byte/short = 0.
    """
    return (struct.pack(">i", 0) + b"\x00\x00" + bytes([gamemode & 0xFF]) +
            struct.pack(">i", 0) + bytes([0, 0, 0]))


def stack_present(raw):
    return bool(raw) and raw[0] == 1


def stack_info(raw):
    """Return (itemId, count, meta) for a raw 534 ItemStack (with presence byte)."""
    if not stack_present(raw):
        return None
    item_id, count, meta = struct.unpack_from(">Hih", raw, 1)
    return item_id, count, meta


def stack_set_count(raw, count):
    if count <= 0:
        return make_null_item()
    b = bytearray(raw if stack_present(raw) else b"\x01" + make_item_stack(1, 1, 0))
    struct.pack_into(">i", b, 3, count)
    return bytes(b)


def stack_same_kind(a, b):
    ia, ib = stack_info(a), stack_info(b)
    if ia is None or ib is None:
        return False
    return ia[0] == ib[0] and ia[2] == ib[2]


def build_10500():
    """10500 (375 id 196, world info) — собрано вручную по read():
      78900: writeUTF("world") + u8 entries=0
      45110: TEXT message: byte 0 (15210.TEXT), color 0xFF (none), readUTF("")
      UUID (16 нулей), int 0, 50010 ordinal 0 (DEFAULT), boolean false,
      float 0.0, float 0.0
    """
    return (write_utf("world") + b"\x00" + b"\x00\xff\x00\x00" + b"\x00" * 16 +
            struct.pack(">i", 0) + b"\x00" + b"\x00" +
            struct.pack(">f", 0.0) + struct.pack(">f", 0.0))

# RSA-ключ для 6151-хендшейка (соединение "SC" после Redirect).
_RSA_KEY = rsa.generate_private_key(public_exponent=65537, key_size=1024)
_RSA_PUB_DER = _RSA_KEY.public_key().public_bytes(
    serialization.Encoding.DER, serialization.PublicFormat.SubjectPublicKeyInfo)
_RSA_TOKEN = os.urandom(4)
_SC_IV = b"\xff" * 16


def sc_key(seed):
    """7892.else + 7892.do: ключ = base64(utf8(seed)), обрез/доп. пробелами до 16 симв.
    Java-факт (проверено вызовом дампнутого 7892): SecretKeySpec(getEncoded(), "AES")
    = сами 16 ASCII-байт этой строки. IV = FF*16, AES/CBC/PKCS5Padding."""
    b = base64.b64encode(seed.encode("utf-8")).decode("ascii")
    if len(b) > 16:
        b = b[:16]
    elif len(b) < 16:
        b = b + " " * (16 - len(b))
    return b.encode("ascii")


def sc_encrypt(key, data):
    padder = _sym_pad.PKCS7(128).padder()
    p = padder.update(data) + padder.finalize()
    e = _SymCipher(_sym_alg.AES(key), _sym_modes.CBC(_SC_IV)).encryptor()
    return e.update(p) + e.finalize()


def sc_decrypt(key, data):
    d = _SymCipher(_sym_alg.AES(key), _sym_modes.CBC(_SC_IV)).decryptor()
    p = d.update(data) + d.finalize()
    unpadder = _sym_pad.PKCS7(128).unpadder()
    return unpadder.update(p) + unpadder.finalize()



def ascii_runs(b, minlen=4):
    runs = re.findall(rb"[ -~]{4,}", b)
    return " | ".join(r.decode("ascii", "replace") for r in runs)[:400]


def decode_inner375(iid, ib):
    if iid == 7948 and len(ib) >= 8:
        return "PING long=%d" % struct.unpack_from(">q", ib, 0)[0]
    if iid == 4969:
        out = []
        off = 0
        try:
            while off + 2 <= len(ib):
                n = struct.unpack_from(">H", ib, off)[0]; off += 2
                name = ib[off:off + n].decode("utf-8", "replace"); off += n
                if off >= len(ib): break
                t = ib[off]; off += 1
                if t == 1:
                    n2 = struct.unpack_from(">H", ib, off)[0]; off += 2
                    val = ib[off:off + n2].decode("utf-8", "replace"); off += n2
                else:
                    val = "<type %d>" % t
                out.append("%s=%s" % (name, val))
            return "; ".join(out)[:500]
        except Exception as e:
            return "4969 parse err " + repr(e)
    return ""


def read_utf16(b, off):
    n = struct.unpack_from(">H", b, off)[0]
    s = b[off + 2:off + 2 + n * 2].decode("utf-16-be", "replace")
    return s, off + 2 + n * 2


def read_byte_array(b, off):
    n = struct.unpack_from(">H", b, off)[0]
    return b[off + 2:off + 2 + n], off + 2 + n


def read_utf(b, off):
    n = struct.unpack_from(">H", b, off)[0]
    s = b[off + 2:off + 2 + n].decode("utf-8", "replace")
    return s, off + 2 + n


def write_utf(s):
    d = s.encode("utf-8")
    return struct.pack(">H", len(d)) + d


def parse_login(b):
    """80400.read(): UUID(2 long), String login, String character, String session,
    String ?, boolean, boolean, String mac."""
    u = b[0:16]
    off = 16
    out = {"uuid": u.hex()}
    for key in ("login", "character", "session", "s4"):
        v, off = read_utf(b, off)
        out[key] = v
    out["b1"] = bool(b[off]); out["b2"] = bool(b[off + 1]); off += 2
    mac, off = read_utf(b, off)
    out["mac"] = mac
    out["rest"] = b[off:].hex()
    return out


class Conn(threading.Thread):
    _shared_inventory = None

    def __init__(self, sock, addr, port):
        super().__init__(daemon=True)
        self.sock = sock
        self.addr = addr
        self.port = port
        self.buf = b""
        self.is_http = None
        self.proto = None
        self.sc_key = None
        self.gamemode = GAMEMODE
        # Client-side player inventory, window id 0. The client's inventory-backed
        # container (5730) has exactly 40 slots: an ArrayList.get(40) in its
        # WindowItems handler crashes, so WindowItems must carry precisely 40 stacks.
        if Conn._shared_inventory is None:
            inv = {}
            inv[36] = b"\x01" + make_item_stack(1, 64, 0)   # stone
            inv[37] = b"\x01" + make_item_stack(4, 64, 0)   # cobblestone
            inv[38] = b"\x01" + make_item_stack(5, 32, 0)   # oak planks
            inv[39] = b"\x01" + make_item_stack(20580, 1, 0)  # custom item after wood
            # 9th slot (0-based index 8). Item 205 doesn't exist in the client registry
            # ("Invalid item id: 205"); the custom item requested earlier is 20580.
            inv[8] = b"\x01" + make_item_stack(20580, 1, 0)
            Conn._shared_inventory = inv
        self.inventory_items = Conn._shared_inventory
        self.cursor_stack = make_null_item()
        self._inv_model_open = False
        self._drag_stack = None
        self._drag_slots = []

    def log(self, *a):
        print("[%s][%d]" % (time.strftime("%H:%M:%S"), self.port), *a, flush=True)

    def send_packet(self, pid, body):
        payload = struct.pack(">H", pid) + body
        self.sock.sendall(struct.pack(">I", len(payload)) + payload)
        self.log("SENT packet id=%d len=%d body=%s" % (pid, len(payload), body[:120].hex(" ")))

    def run(self):
        self.log("ACCEPT from", self.addr)
        self.sock.settimeout(120)
        try:
            while True:
                data = self.sock.recv(65536)
                if not data:
                    self.log("EOF from", self.addr)
                    break
                self.buf += data
                if self.is_http is None:
                    if self.buf[:4] in (b"GET ", b"POST", b"HEAD"):
                        self.is_http = True
                    elif len(self.buf) >= 4 and b"\r\n\r\n" not in self.buf:
                        self.is_http = False
                if self.is_http:
                    if b"\r\n\r\n" not in self.buf:
                        continue
                    hdr, _, rest = self.buf.partition(b"\r\n\r\n")
                    first = hdr.split(b"\r\n", 1)[0].decode("latin1")
                    self.log("HTTP", first)
                    if "--hold" in sys.argv:
                        self.log("HOLD no reply")
                        self.buf = rest
                        continue
                    try:
                        body = open("response.json", "rb").read() if os.path.exists("response.json") else b"[]"
                    except Exception:
                        body = b"[]"
                    self.sock.sendall(b"HTTP/1.1 200 OK\r\nContent-Type: application/json\r\n"
                                      b"Content-Length: " + str(len(body)).encode() +
                                      b"\r\nConnection: keep-alive\r\n\r\n" + body)
                    self.log("HTTP -> 200 (%d bytes JSON)" % len(body))
                    self.buf = rest
                    continue
                # -------- бинарный протокол: int32 length + payload --------
                while len(self.buf) >= 4:
                    ln = struct.unpack_from(">I", self.buf, 0)[0]
                    if ln < 2 or ln > 10_000_000:
                        self.log("BAD frame len", ln, "buf", self.buf[:80].hex(" "))
                        self.buf = b""
                        break
                    if len(self.buf) < 4 + ln:
                        break
                    payload = self.buf[4:4 + ln]
                    self.buf = self.buf[4 + ln:]
                    self.handle_packet(payload)
        except socket.timeout:
            self.log("timeout", self.addr)
        except Exception as e:
            self.log("err", repr(e))
        finally:
            try:
                self.sock.close()
            except Exception:
                pass

    def handle_packet(self, payload):
        if self.proto is None:
            self.proto = 375 if payload[:2] == b"\x00\x01" else 6151
        if self.proto == 6151:
            self.handle_6151(payload)
            return
        pid = struct.unpack_from(">H", payload, 0)[0]
        body = payload[2:]
        BACKEND["conn"] = self
        self.log("PACKET id=%d len=%d body=%s" % (pid, len(payload), body[:200].hex(" ")))
        if pid == 1:  # 80400 login
            try:
                info = parse_login(body)
                self.log("LOGIN", info)
            except Exception as e:
                self.log("parse_login fail", e)
            # Ответ: 80500 redirect (id 912) — host, port, token
            token = "token"
            self.send_packet(912, write_utf(REDIRECT_HOST) + struct.pack(">i", REDIRECT_PORT) + write_utf(token))

    def send_6151(self, pid, body=b""):
        payload = bytes([pid]) + body
        if self.sc_key is not None:
            payload = sc_encrypt(self.sc_key, payload)
            self.log("encrypt -> %d bytes" % len(payload))
        self.sock.sendall(struct.pack(">I", len(payload)) + payload)
        self.log("SENT 6151 id=%d len=%d body=%s" % (pid, len(payload), body[:60].hex(" ")))

    def send_all_chunks(self, why=""):
        # Initial view: the playable PDA map is a 66x34 chunk grid. Send a square
        # centred on the new spawn (middle of the lower map), not the old 0,0 plaza.
        if not hasattr(self, "_map_chunks_sent"):
            self._map_chunks_sent = set()
        if not hasattr(self, "_player_map_chunk"):
            self._player_map_chunk = (int(MAP_WORLD.spawn[0]) // 16, int(MAP_WORLD.spawn[2]) // 16)
        self.send_map_chunks_around(*self._player_map_chunk, why=why)

    def send_map_chunks_around(self, pcx, pcz, radius=3, why=""):
        """Push newly visible map chunks8741 around player chunk (incremental)."""
        if MAP_WORLD is None:
            return 0
        pending = []
        for dz in range(-radius, radius + 1):
            for dx in range(-radius, radius + 1):
                cc = (pcx + dx, pcz + dz)
                if cc in self._map_chunks_sent or not MAP_WORLD.valid_chunk(*cc):
                    continue
                pending.append((dx * dx + dz * dz, cc))
        pending.sort(key=lambda t: t[0])  # centre first, then surrounding rings
        sent = 0
        for _, (cx, cz) in pending:
            body = MAP_WORLD.build_chunk_8741(cx, cz)
            if body is None:
                continue
            self.send_6151(51, body)
            self._map_chunks_sent.add((cx, cz))
            sent += 1
        if sent:
            self.log("MAP: sent %d new terrain chunks 8741 around chunk (%d,%d), total=%d (%s)" %
                     (sent, pcx, pcz, len(self._map_chunks_sent), why))
        return sent

    def send_window_items(self, why=""):
        """S2C 6151 id=104 class 5061: window id + ItemStack[40] for the player inventory."""
        count = 40
        parts = [struct.pack(">BH", 0, count)]
        for slot in range(count):
            parts.append(self.inventory_items.get(slot, make_null_item()))
        self.send_6151(104, b"".join(parts))
        items = ["%d:%s" % (s, raw[1:].hex()) for s, raw in sorted(self.inventory_items.items())]
        self.log("sent WindowItems id=104 slots=%d items=%s (%s)" % (count, items, why))

    def send_set_slot(self, window_id, slot, raw_stack, why=""):
        """S2C 6151 id=103 class 2741: byte windowId, short slot, ItemStack."""
        if not raw_stack:
            raw_stack = make_null_item()
        body = struct.pack(">bh", window_id if window_id < 128 else window_id - 256, slot) + raw_stack
        self.send_6151(103, body)
        self.log("sent SetSlot id=103 window=%d slot=%d stack=%s (%s)" %
                 (window_id, slot, raw_stack.hex(), why))

    def handle_creative_action(self, body):
        """C2S 6151 id=107 class 4341 (creative inventory action / NEI give)."""
        if len(body) < 3:
            self.log("creative action too short:", body.hex(" "))
            return
        slot = struct.unpack_from(">h", body, 0)[0]
        raw = trim_packet_padding(body[2:])
        if not raw or raw[0] not in (0, 1):
            self.log("creative action bad stack prefix slot=%d raw=%s" % (slot, raw[:32].hex(" ")))
            return
        if raw[0] == 0:
            parsed = "<empty>"
            stack = make_null_item()
        else:
            # short itemId, int count, short meta, bool hasTag, byte extraCount
            stack = raw
            if len(stack) >= 10:
                item_id, amount, meta = struct.unpack_from(">Hih", stack, 1)
                parsed = "id=%d count=%d meta=%d len=%d" % (item_id, amount, meta, len(stack))
            else:
                parsed = "short stack len=%d raw=%s" % (len(stack), stack.hex(" "))
        self.log("CREATIVE_ACTION id=107 slot=%d %s raw=%s" % (slot, parsed, stack[:80].hex(" ")))
        if slot >= 0:
            if stack[0] == 0:
                self.inventory_items.pop(slot, None)
            else:
                self.inventory_items[slot] = stack
            self.send_set_slot(0, slot, stack, "ack creative action")
        else:
            # slot -1 puts the item on the creative cursor (NEI give-to-cursor).
            self.send_set_slot(-1, -1, stack, "NEI cursor")

    def _set_inventory_slot(self, slot, raw, why=""):
        if stack_present(raw):
            self.inventory_items[slot] = raw
        else:
            self.inventory_items.pop(slot, None)
            raw = make_null_item()
        self.send_set_slot(0, slot, raw, why)

    def _set_cursor(self, raw, why=""):
        if not stack_present(raw):
            raw = make_null_item()
        self.cursor_stack = raw
        self.send_set_slot(-1, -1, raw, why)

    def handle_click_window(self, body):
        """C2S 6151 id=102 class 1061 (vanilla ClickWindow), enough for normal inventory use.

        Fields: byte windowId, short slot, byte button, short actionNumber, byte mode,
        ItemStack clickedItem (the client's predicted cursor stack after the click).
        Server answers with SetSlot (id=103) packets for changed slots and cursor (-1/-1).
        """
        try:
            wid, slot, button, action, mode = struct.unpack_from(">bhbhb", body, 0)
        except Exception as e:
            self.log("CLICK_WINDOW parse err", repr(e), body[:80].hex(" "))
            return
        clicked = trim_packet_padding(body[7:])
        info = stack_info(clicked)
        self.log("CLICK_WINDOW id=102 window=%d slot=%d button=%d action=%d mode=%d clicked=%s" %
                 (wid, slot, button, action, mode,
                  ("id=%d count=%d meta=%d" % info) if info else clicked[:24].hex(" ")))
        cursor = self.cursor_stack if stack_present(getattr(self, "cursor_stack", make_null_item())) else make_null_item()
        cinfo = stack_info(cursor)

        if mode == 5:
            # Drag painting/distribution. Observed encoding:
            #   slot=-999 button=0  -> start drag with current cursor stack
            #   slot>=0  button=1  -> add hovered slot to the drag path
            #   slot=-999 button=2  -> end drag, place one item in every path slot
            if slot < 0 and button == 0:
                self._drag_stack = cursor if cinfo is not None else None
                self._drag_slots = []
                self.log("DRAG start cursor=%s" % (str(cinfo) if cinfo else "empty"))
            elif slot >= 0 and button == 1:
                if getattr(self, "_drag_stack", None) is not None and slot <= 39:
                    if slot not in self._drag_slots:
                        self._drag_slots.append(slot)
                    self.log("DRAG hover slot=%d path=%s" % (slot, self._drag_slots))
            elif slot < 0 and button == 2:
                drag_stack = getattr(self, "_drag_stack", None)
                if drag_stack is not None:
                    placed = 0
                    for dst in self._drag_slots:
                        dst_stack = self.inventory_items.get(dst, make_null_item())
                        dinfo = stack_info(dst_stack)
                        if dinfo is None:
                            self._set_inventory_slot(dst, stack_set_count(drag_stack, 1), "drag place")
                            placed += 1
                        elif stack_same_kind(dst_stack, drag_stack) and dinfo[1] < 64:
                            self._set_inventory_slot(dst, stack_set_count(dst_stack, dinfo[1] + 1), "drag add")
                            placed += 1
                    if self.gamemode != 1 and cinfo is not None and placed:
                        # Survival consumes items from cursor; creative painting duplicates them.
                        left = cinfo[1] - placed
                        self._set_cursor(stack_set_count(cursor, left) if left > 0 else make_null_item(), "drag finish")
                    self.log("DRAG finish path=%s placed=%d creative=%s" % (self._drag_slots, placed, self.gamemode == 1))
                self._drag_stack = None
                self._drag_slots = []
            return

        if slot == -999:
            # Click outside the inventory: throw/drop from cursor.
            if mode == 0 and cinfo is not None:
                if button == 0:
                    self._set_cursor(make_null_item(), "drop cursor stack")
                else:
                    self._set_cursor(stack_set_count(cursor, cinfo[1] - 1), "drop one from cursor")
            return

        if slot < 0 or slot > 44:
            return
        slot_stack = self.inventory_items.get(slot, make_null_item())
        sinfo = stack_info(slot_stack)

        if mode == 0:
            if button == 0:  # left click
                if cinfo is None and sinfo is not None:
                    self._set_inventory_slot(slot, make_null_item(), "pick up")
                    self._set_cursor(slot_stack, "pick up")
                elif cinfo is not None and sinfo is None:
                    self._set_inventory_slot(slot, cursor, "place stack")
                    self._set_cursor(make_null_item(), "place stack")
                elif cinfo is not None and sinfo is not None:
                    if stack_same_kind(cursor, slot_stack):
                        free = 64 - sinfo[1]
                        move = min(free, cinfo[1])
                        if move > 0:
                            self._set_inventory_slot(slot, stack_set_count(slot_stack, sinfo[1] + move), "merge")
                            left = cinfo[1] - move
                            self._set_cursor(stack_set_count(cursor, left) if left > 0 else make_null_item(), "merge")
                    else:
                        self._set_inventory_slot(slot, cursor, "swap")
                        self._set_cursor(slot_stack, "swap")
            elif button == 1:  # right click
                if cinfo is None and sinfo is not None:
                    take = (sinfo[1] + 1) // 2
                    self._set_inventory_slot(slot, stack_set_count(slot_stack, sinfo[1] - take), "split")
                    self._set_cursor(stack_set_count(slot_stack, take), "split")
                elif cinfo is not None and sinfo is None:
                    self._set_inventory_slot(slot, stack_set_count(cursor, 1), "place one")
                    left = cinfo[1] - 1
                    self._set_cursor(stack_set_count(cursor, left) if left > 0 else make_null_item(), "place one")
                elif cinfo is not None and sinfo is not None:
                    if stack_same_kind(cursor, slot_stack) and sinfo[1] < 64:
                        self._set_inventory_slot(slot, stack_set_count(slot_stack, sinfo[1] + 1), "add one")
                        left = cinfo[1] - 1
                        self._set_cursor(stack_set_count(cursor, left) if left > 0 else make_null_item(), "add one")
                    else:
                        self._set_inventory_slot(slot, cursor, "swap")
                        self._set_cursor(slot_stack, "swap")
        elif mode == 1:  # shift-click: quick move between hotbar and main inventory
            if sinfo is not None:
                if 36 <= slot <= 44:
                    candidates = list(range(9, 36))
                elif 9 <= slot <= 35:
                    candidates = list(range(36, 45))
                else:
                    candidates = []
                remaining = sinfo[1]
                changed = []
                for dst in candidates:
                    if remaining <= 0:
                        break
                    dst_stack = self.inventory_items.get(dst, make_null_item())
                    dinfo = stack_info(dst_stack)
                    if dinfo is None:
                        put = min(remaining, 64)
                        self.inventory_items[dst] = stack_set_count(slot_stack, put)
                        remaining -= put
                        changed.append(dst)
                    elif stack_same_kind(dst_stack, slot_stack) and dinfo[1] < 64:
                        put = min(remaining, 64 - dinfo[1])
                        self.inventory_items[dst] = stack_set_count(dst_stack, dinfo[1] + put)
                        remaining -= put
                        changed.append(dst)
                if changed:
                    new_src = stack_set_count(slot_stack, remaining) if remaining > 0 else make_null_item()
                    self._set_inventory_slot(slot, new_src, "shift-click source")
                    for dst in changed:
                        self.send_set_slot(0, dst, self.inventory_items.get(dst, make_null_item()), "shift-click dest")
        elif mode == 2:  # number key: swap with hotbar slot 36+button
            if 0 <= button <= 8:
                hot = 36 + button
                if hot != slot:
                    self._set_inventory_slot(slot, self.inventory_items.get(hot, make_null_item()), "number-key swap")
                    self._set_inventory_slot(hot, slot_stack, "number-key swap")
        elif mode == 3:  # middle click in creative: clone slot to cursor
            if sinfo is not None:
                self._set_cursor(slot_stack, "creative clone")
        elif mode == 4:  # drop key
            if sinfo is not None:
                left = 0 if button == 1 else sinfo[1] - 1
                self._set_inventory_slot(slot, stack_set_count(slot_stack, left) if left > 0 else make_null_item(), "drop")
        elif mode == 6:  # double click: collect matching items onto cursor
            if cinfo is not None:
                total = cinfo[1]
                for other in list(self.inventory_items):
                    if total >= 64:
                        break
                    st = self.inventory_items.get(other, make_null_item())
                    oi = stack_info(st)
                    if oi is not None and stack_same_kind(st, cursor):
                        take = min(64 - total, oi[1])
                        total += take
                        self._set_inventory_slot(other, stack_set_count(st, oi[1] - take), "collect")
                self._set_cursor(stack_set_count(cursor, total), "collect")

    def switch_gamemode(self, mode):
        """Live game-mode change: S2C 6151 id=9 class 2661 (respawn packet, same dimension).

        The client only reloads the world when packet.false (dimension id) differs from
        the player's current dimension; with 0 it just switches controller gamemode.
        Fields: int dimension=0, byte difficulty=0, byte gamemode (8341.do()),
        short worldType=0, string16 levelType="".
        """
        mode &= 0xFF
        if mode not in (0, 1, 2):
            self.log("switch_gamemode: unsupported mode", mode)
            return
        self.gamemode = mode
        body = struct.pack(">iBBH", 0, 0, mode, 0) + b"\x00\x00"
        self.send_6151(9, body)
        self.log("SWITCH GAMEMODE -> code=%d (0 survival, 1 creative, 2 adventure), sent 2661 id=9" % mode)

    def echo_inventory_model(self, why=""):
        """Send inner 375 id=137 (class 6944) back.

        On E the client asks the server to build a 6674 model (9494 player data +
        829 inventory grid). Mirroring 6944 makes the client build this model from
        its live player inventory; doing it again refreshes an already open screen.
        """
        inner = struct.pack(">Hi", 137, -1)
        self.send_6151(249, struct.pack(">i", len(inner)) + inner)
        self._inv_model_open = True
        self.log("echo 6944 inventory-model request id=-1 (%s)" % why)

    def send_inner375(self, iid, payload):
        inner = struct.pack(">H", iid) + payload
        self.send_6151(249, struct.pack(">i", len(inner)) + inner)

    def sync_custom_inventory_slot(self, slot, raw_stack):
        """S2C inner 414 = class7348(int slot, ItemStack): slot update for the
        Stalcraft player model (6674 -> 829 grid). Sent before refreshing 6944."""
        try:
            self.send_inner375(414, struct.pack(">i", slot) + raw_stack)
            self.log("sent inner7348 custom inventory slot=%d stack=%s" % (slot, raw_stack[:60].hex(" ")))
        except Exception as e:
            self.log("send inner7348 err", repr(e))

    def sync_player_grid_slot(self, slot, raw_stack):
        """Push one stack into the Stalcraft character/inventory model (screen on E).

        S2C 6151 id=1084 class8734 extends118 is a compressed reactive-model update.
        Parent118: short requestId (0 means apply directly to 9115.break(player)=W),
        short result code. 8734: byte target top-level model, short change count,
        then 0094 path records (byte top-level id, byte child id, short slot) and
        a parallel list of 534 ItemStacks. In W (6674) children are [0]=9494 player
        equipment, [1]=829 inventory grid; the grid has one child [0]=0954 map.
        """
        try:
            if not stack_present(raw_stack):
                raw_stack = make_null_item()
            changes = bytes([1]) + struct.pack(">H", 1) + bytes([1, 0]) + struct.pack(">h", slot) + raw_stack
            compressed = gzip.compress(changes, compresslevel=6, mtime=0)
            body = struct.pack(">hh", 0, 0) + struct.pack(">ii", len(compressed), len(changes)) + compressed
            # 1084 is an inner 375-registry id, so it must be wrapped in outer 6151 id=249.
            self.send_inner375(1084, body)
            self.log("sent model8734 patch top=1/child=0/slot=%d stack=%s zlen=%d" %
                     (slot, raw_stack[:50].hex(" "), len(compressed)))
            trace_packet("SENT id=1084 8734 model patch target=829 child=0 slot=%d stack=%s" %
                         (slot, raw_stack[:50].hex(" ")))
        except Exception as e:
            self.log("send model8734 err", repr(e))

    def give_item(self, item_id, count=64, meta=0, slot=None):
        """Give `count` items, filling stacks of up to 64 in window-0 inventory.

        Every changed slot is sent both as vanilla SetSlot and as a Stalcraft reactive
        model patch (8734); large requested counts spill into additional free slots.
        """
        if not (0 <= item_id <= 65535):
            self.log("GIVE: invalid item id", item_id)
            return None
        total = max(1, min(int(count), 4096))
        meta &= 0xFFFF
        order = list(range(36, 40)) + list(range(0, 36))
        if slot is not None and not (0 <= slot <= 39):
            self.log("GIVE: invalid slot", slot)
            return None
        remaining = total
        touched = []
        first_slot = None

        def put(dst, raw, why):
            nonlocal first_slot
            self._set_inventory_slot(dst, raw, why)
            if dst not in touched:
                touched.append(dst)
            if first_slot is None:
                first_slot = dst
            info = stack_info(raw)
            self.log("GIVE item id=%d meta=%d -> slot %d count=%d (%s)" %
                     (item_id, meta, dst, info[1] if info else 0, why))
            trace_packet("GIVE id=%d meta=%d -> slot=%d count=%d (%s)" %
                         (item_id, meta, dst, info[1] if info else 0, why))

        if slot is not None:
            # Explicit slot: put this item there (replace old contents), max one stack.
            take = min(remaining, 64)
            put(slot, b"\x01" + make_item_stack(item_id, take, meta), "give explicit")
            remaining -= take
        else:
            # First top up existing stacks of the same item/meta.
            for candidate in order:
                if remaining <= 0:
                    break
                st = self.inventory_items.get(candidate)
                info = stack_info(st)
                if info is not None and info[0] == item_id and info[2] == meta and info[1] < 64:
                    take = min(remaining, 64 - info[1])
                    put(candidate, stack_set_count(st, info[1] + take), "give merge")
                    remaining -= take

        # Fill free slots with stacks of up to 64 (also handles spills over 64).
        skip_first = slot is not None
        for candidate in order:
            if remaining <= 0:
                break
            if skip_first and candidate == slot:
                continue
            if not stack_present(self.inventory_items.get(candidate, make_null_item())):
                take = min(remaining, 64)
                put(candidate, b"\x01" + make_item_stack(item_id, take, meta), "give stack")
                remaining -= take

        given = total - remaining
        if given == 0:
            self.log("GIVE: inventory full or no empty slot for id=%d x%d" % (item_id, total))
            return None
        self.log("GIVE total id=%d meta=%d requested=%d placed=%d slots=%s" %
                 (item_id, meta, total, given, touched))
        if getattr(self, "_inv_model_open", False):
            # Update every changed slot in the actual Stalcraft character model.
            for changed in touched:
                self.sync_player_grid_slot(changed, self.inventory_items[changed])
            self.echo_inventory_model("refresh after give")
        return first_slot

    def handle_6151(self, payload):
        if self.sc_key is not None:
            payload = sc_decrypt(self.sc_key, payload)
        pid = payload[0]
        body = payload[1:]
        self.log("PACKET6151 id=%d len=%d body=%s" % (pid, len(payload), body[:120].hex(" ")))
        # Clean trace: omit per-tick keepalives (10, 12, 13), show every other outer packet.
        if pid not in (10, 12, 13):
            trace_packet("OUTER id=%d wirelen=%d body=%s" % (pid, len(payload), body[:160].hex(" ")))
        try:
            self.log("DECODED id=%d: %s" % (pid, ascii_runs(body)))
            if pid == 249 and len(body) >= 4:
                ln = struct.unpack_from(">i", body, 0)[0]
                inner = body[4:4 + ln]
                if len(inner) >= 2:
                    iid = struct.unpack_from(">H", inner, 0)[0]
                    ib = inner[2:]
                    self.log("  INNER375 id=%d len=%d text=%s %s" % (iid, len(ib), ascii_runs(ib), decode_inner375(iid, ib)))
                    if iid not in (288, 506, 466, 540, 613, 1083, 683):
                        trace_packet("  INNER id=%d len=%d body=%s" % (iid, len(ib), ib[:160].hex(" ")))
        except Exception as e:
            self.log("decode err", repr(e))
        if pid == 2:  # 5151: SC login (new:byte, username, host, port)
            n = body[0]
            off = 1
            user, off = read_utf16(body, off)
            host, off = read_utf16(body, off)
            port = struct.unpack_from(">i", body, off)[0]
            self.log("SC_LOGIN new=%d user=%r host=%r port=%d" % (n, user, host, port))
            # ВАЖНО: клиент включает шифр сразу после ОТПРАВКИ своего 5151 (6113.break(6151):
            # пишет пакет наружу и в конце if (v1 instanceof 5151) ставит Cipher'ы).
            # Поэтому ответ 9361 надо слать уже зашифрованным, без эха 5151.
            seed = user
            self.sc_key = sc_key(seed)
            self.log("sc_key(%r) = %s" % (seed, self.sc_key.hex()))
            b = (struct.pack(">H", len(_RSA_PUB_DER)) + _RSA_PUB_DER +
                 struct.pack(">H", len(_RSA_TOKEN)) + _RSA_TOKEN)
            self.send_6151(253, b)   # 9361: encryption request
        elif pid == 252:  # 7761: encryption response (encrypted secret, encrypted token)
            enc_secret, off = read_byte_array(body, 0)
            enc_token, off = read_byte_array(body, off)
            self.log("ENC_RESPONSE secret=%d token=%d" % (len(enc_secret), len(enc_token)))
            try:
                sec = _RSA_KEY.decrypt(enc_secret, asym_padding.PKCS1v15())
                tok = _RSA_KEY.decrypt(enc_token, asym_padding.PKCS1v15())
                self.log("DECRYPT secret=%s token_ok=%s" % (sec.hex(), tok == _RSA_TOKEN))
            except Exception as e:
                self.log("decrypt err", repr(e))
            # Ответ сервера: 7761 (id 252) с пустыми массивами.
            # По приёму 7761 клиент (8403.break(7761)) шлёт 2141 и 9203 (UUID+session).
            self.send_6151(252, b"\x00\x00\x00\x00")
        elif pid == 0:  # 5141 request -> answer with 8461 (id 52) chunk data
            val = struct.unpack_from(">i", body, 0)[0]	
            self.log("5141 request val=%d -> chunk 8461 (52) with blocks" % val)
            # 8461: int cx, int cz, short count, int len, bytes
            # block: short (x<<12 | z<<8 | y), short (id<<4 | meta)
            if not getattr(self, "_sent_full_chunks", False):
                self.send_all_chunks("5141 request (once)")
                self._sent_full_chunks = True
            # 375 packet 8464 (id 151): loadscreen text + ready flag -> 8545.case=true.
            # ВАЖНО: шлём ОДИН раз — каждый повтор сбрасывает protected/таймер обратно на 10 сек!
            if not getattr(self, "_sent8464", False):
                inner = struct.pack(">H", 151) + write_utf("world") + write_utf("ready") + b"\x01"
                self.send_6151(249, struct.pack(">i", len(inner)) + inner)
                self._sent8464 = True
                self.log("sent 8464 (id 151) loadscreen ready (once)")
            if not getattr(self, "_sent5651", False):
                self.send_6151(10, b"\x00")   # 5651: player join (handler 0559 -> 1659.class() -> FINISHED_CONNECTION)
                self._sent5651 = True
                self.log("sent 5651 (id 10) player join -> 1659.class()")
        elif pid == 249:  # 1558 wrapper: inner 375 packet
            ln = struct.unpack_from(">i", body, 0)[0]
            inner = body[4:4 + ln]
            iid = struct.unpack_from(">H", inner, 0)[0]
            if iid == 288:   # 375 id 288 = class 7948 (ping long) -> echo back
                self.send_6151(249, struct.pack(">i", len(inner)) + inner)
                self.log("7948 ping echo")
                if getattr(self, "_sent5651", False):
                    if not getattr(self, "_sent5141probe", False):
                        self.send_6151(0, struct.pack(">i", 0))   # probe: 5141 -> client должен эхо-нуть
                        self._sent5141probe = True
                        self.log("PROBE sent 6151 id=0 (5141) after world — ждём эхо от клиента")
                    self._ping_n = getattr(self, "_ping_n", 0) + 1
            elif iid == 137:  # class 6944 (extends request 293): client asks for player/inventory model
                # The handler on the other side builds a 6674 model from the local player
                # (9494 player data + 829 inventory grid). Probe: mirror the request back.
                self.echo_inventory_model("client request id=%d" % struct.unpack_from(">i", ib, 0)[0])
            elif iid == 695 and not getattr(self, "_sent_teleport", False):
                # wire 695 = class 2544: client closed the loadscreen and confirmed the join.
                # Put the local player above the plaza and look down so the blocks are in view.
                _spawn = MAP_WORLD.spawn if MAP_WORLD is not None else (8.5, 68.0, 8.5)
                self.send_6151(34, build_teleport_9841(0, _spawn[0], _spawn[1], _spawn[2], 0.0, 90.0))
                self._sent_teleport = True
                self.log("client confirmed join (2544) -> teleport to PDA map spawn (%.1f,%.1f,%.1f) pitch=90" % tuple(_spawn))
                # Populate the player's own window (id 0) so the inventory screen and NEI
                # have real ItemStack[] state instead of an uninitialised container.
                self.send_window_items("after join confirmation")
            elif iid == 394:  # 72900: chat message typed by the player
                try:
                    ib = inner[2:]
                    n = struct.unpack_from(">H", ib, 0)[0]
                    text = ib[2:2 + n].decode("utf-8", "replace").strip()
                    self.log("CHAT text=%r" % text)
                    m = re.match(r"^/(?:gm|gamemode|режим)\s+([012])\s*$", text, re.I)
                    if m:
                        self.switch_gamemode(int(m.group(1)))
                    # /give <id> [count] [meta] [slot]
                    # /give <player> <id> [count] [meta] [slot]  (vanilla-style, player ignored)
                    # Same player inventory as window id 0 (the ordinary E inventory):
                    # /give, /item, /inv, /add and Russian aliases all call give_item().
                    m = re.match(r"^/(?:give|item|inv|add|выдать|выдача|инв|добавить)\s+(.+?)\s*$", text, re.I)
                    if m:
                        args = m.group(1).split()
                        if args and not args[0].lstrip("+-").isdigit():
                            args = args[1:]  # strip nickname like MemoryError
                        try:
                            if not args:
                                raise ValueError("missing id")
                            item_id = int(args[0])
                            count = int(args[1]) if len(args) > 1 else 64
                            meta = int(args[2]) if len(args) > 2 else 0
                            slot = int(args[3]) if len(args) > 3 else None
                            self.give_item(item_id, count, meta, slot)
                        except Exception as e:
                            self.log("GIVE syntax error:", repr(e), "args=", args)
                            trace_packet("GIVE syntax error args=%r" % (args,))
                except Exception as e:
                    self.log("chat parse err", repr(e))
        elif pid == 13 and len(body) >= 32:
            # Player position packet 7651: first double is world X, fourth is world Z.
            # When the player enters another chunk, stream the newly visible part of
            # the PDA terrain. Nothing is sent until the initial 5141 world handshake.
            try:
                px, _py_prev, _py_cur, pz = struct.unpack_from(">dddd", body, 0)
                if math.isfinite(px) and math.isfinite(pz):
                    cc = (math.floor(px) // 16, math.floor(pz) // 16)
                    if cc != getattr(self, "_player_map_chunk", None):
                        self._player_map_chunk = cc
                        if getattr(self, "_sent_full_chunks", False) and MAP_WORLD is not None:
                            self.send_map_chunks_around(cc[0], cc[1], radius=3, why="player moved")
            except Exception as e:
                self.log("map movement stream err", repr(e))
        elif pid == 107:  # 4341: creative inventory action (used by NEI to give items)
            self.handle_creative_action(body)
        elif pid == 102:  # 1061: vanilla ClickWindow (non-creative container clicks)
            self.handle_click_window(body)
        elif pid == 101:  # 8451: client closed the custom inventory window
            self._inv_model_open = False
            self.log("client closed window id=%d" % (body[0] if body else -1))
        elif pid == 250:  # 2141: plugin message
            s, off = read_utf16(body, 0)
            n = struct.unpack_from(">H", body, off)[0]
            self.log("PLUGIN channel=%r len=%d data=%s" % (s, n, body[off + 2:off + 2 + n].hex(" ")))
        elif pid == 21:  # 9203: login start (UUID + session)
            self.log("LOGIN_START uuid=%s session=%r tail=%s" % (
                body[:16].hex(), body[18:18 + struct.unpack_from(">H", body, 16)[0]].decode("utf-8", "replace"),
                body[18 + struct.unpack_from(">H", body, 16)[0]:].hex(" ")))
            # Пробуем ответить 8541 (id 1) — "join game" (handler 0492.break(8541)
            # создаёт 0844/6061 и переводит состояние в DOWNLOADING_TERRAIN).
            # case=0, enum="" (в read станет 0451.short), flags=1 (8341= SURVIVAL),
            # final=0, new=0, byte=0, short=0
            b = build_join_game(self.gamemode)
            self.log("JoinGame gamemode code=%d (0 survival, 1 creative, 2 adventure)" % self.gamemode)
            bc = BACKEND.get("conn")
            if bc is not None:
                try:
                    bc.send_packet(196, build_10500())
                    self.log("sent 10500 (world info) over 375 conn")
                except Exception as e:
                    self.log("10500 send err", repr(e))
                time.sleep(0.7)   # дать клиенту обработать 10500 до 8541 (разные соединения!)
            # Правильный путь: 6151-обёртка 1558 (id 249) с вложенным 375-пакетом 10500.
            inner = struct.pack(">H", 196) + build_10500()
            self.send_6151(249, struct.pack(">i", len(inner)) + inner)
            self.log("sent 1558 wrapper with 10500 over SC")
            time.sleep(0.5)
            if os.path.exists("NO_8541"):
                self.log("NO_8541: skip sending 8541 (debug hold)")
                return
            self.send_6151(1, b)


def serve(port):
    s = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
    s.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
    try:
        s.bind(("0.0.0.0", port))
        s.listen(16)
    except OSError as e:
        print("bind fail", port, e, flush=True)
        return
    print("listening 0.0.0.0:%d" % port, flush=True)
    while True:
        c, a = s.accept()
        Conn(c, a, port).start()


if __name__ == "__main__":
    for p in PORTS:
        threading.Thread(target=serve, args=(p,), daemon=True).start()
    try:
        while True:
            time.sleep(1)
    except KeyboardInterrupt:
        pass
