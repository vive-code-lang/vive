"""Check the FLAC framing exports, transactional bit cursors and FFmpeg packet bounds."""

import argparse
import ctypes as ct
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from fixtures import execute, verify_reference
from reference import ROOT

PORT = Path(__file__).resolve().parent
READER = ROOT / "core/std/bit_reader.vive"
U64, PTR, SIZE = ct.c_uint64, ct.c_void_p, ct.c_size_t
VIEW = [PTR, SIZE]
SENTINEL = 0xdecafbad
MASK = (1 << 64) - 1
# RFC 9639 Appendix D.1: one stereo sample, a fixed block, CRC8 BF and CRC16 AA9A.
EXAMPLE = bytes.fromhex(
    "664c6143800000221000100000000f00000f0ac442f000000001"
    "3e84b41807dc690307586a3dad1a2e0ffff869180000bf0358fd03128baa9a"
)


class Exports:
    def __init__(self, tmp, native):
        # Observe the caller's updated pos on both branches, including refusal.
        fixture = tmp / "cursor.vive"
        wrappers = []
        for name, args, call in [("bits_read", "width:word", "width"),
                                 ("bits_unary", "", ""),
                                 ("bits_unary_bounded", "maximum:word", "maximum")]:
            wrappers.append(f"""proc {name}_pos in src:bytes pos:word {args} out?:word ok = out err =
  locals val:word
  call {name} src pos {call} val -> done done
done:
  set out pos
  return ok
end""")
        fixture.write_text(f"import {os.path.relpath(READER, tmp.resolve())}\n" + "\n".join(wrappers) + "\n")
        sources = []
        framing = PORT / "flac_framing.vive"
        sig = {
            "flac_stream_info": (framing, VIEW + VIEW),
            "flac_total_samples": (framing, VIEW),
            "flac_frame_header": (framing, VIEW + [U64]*5 + VIEW),
            "flac_frame_footer": (framing, VIEW + [U64]*2),
            "flac_crc16": (framing, VIEW + [U64]*3),
            **{name: (READER, VIEW + [U64]*size) for name, size in
               [("bits_read", 2), ("bits_signed", 2), ("bits_unary", 1), ("bits_unary_bounded", 2)]},
            "bits_read_pos": (fixture, VIEW + [U64]*2),
            "bits_unary_pos": (fixture, VIEW + [U64]),
            "bits_unary_bounded_pos": (fixture, VIEW + [U64]*2),
        }
        for name, (source, _) in sig.items():
            c = tmp / f"{name}.c"
            with c.open("wb") as out:
                subprocess.run([native, "export", source, name, "vive_"+name], stdout=out, check=True)
            sources.append(c)
        library = tmp / "framing.so"
        subprocess.run([os.environ.get("CC", "cc"), "-std=c11", "-O2", "-shared",
                        "-fPIC", "-I", ROOT/"core/runtime", *sources, "-o", library], check=True)
        self.lib = ct.CDLL(str(library))
        for name, (_, parameters) in sig.items():
            func = getattr(self.lib, "vive_"+name)
            func.argtypes = [*parameters, ct.POINTER(U64)]
            func.restype = ct.c_bool

    def call(self, name, src, *args, ok=True):
        result = U64(SENTINEL)
        success = getattr(self.lib, "vive_"+name)(src, len(src), *args, ct.byref(result))
        assert success == ok, (name, args, success)
        if not success:
            assert result.value == SENTINEL
        return result.value

    def info(self, name, src, size, *args, capacity=None, ok=True):
        buf = (ct.c_ubyte * size)(*[0xa5]*size)
        offset = self.call(name, src, *args, buf, size if capacity is None else capacity, ok=ok)
        if not ok:
            assert bytes(buf) == bytes([0xa5])*size
        return offset, struct.unpack(f"<{size//4}I", buf)


def check_bits(lib):
    source = bytes.fromhex("d5aa817643f0bd2911")
    text = "".join(f"{x:08b}" for x in source)
    for pos in range(len(text)+1):
        for width in range(65):
            ok = pos + width <= len(text)
            raw = int(text[pos:pos+width] or "0", 2)
            for operation in ["bits_read", "bits_signed"]:
                value = lib.call(operation, source, pos, width, ok=ok)
                if ok:
                    signed = width and raw >> (width-1) and operation == "bits_signed"
                    assert value == (raw - ((1 << width) if signed else 0)) & MASK
            assert lib.call("bits_read_pos", source, pos, width) == (pos+width if ok else pos)
    for pos, width in [(73, 0), (MASK-1, 3), (MASK, 0), (0, 65)]:
        lib.call("bits_read", source, pos, width, ok=False)
        assert lib.call("bits_read_pos", source, pos, width) == pos
    source = bytes.fromhex("80000000110000")
    text = "".join(f"{x:08b}" for x in source)
    for pos in range(len(text)+1):
        one = text.find("1", pos)
        count = lib.call("bits_unary", source, pos, ok=one >= 0)
        if one >= 0:
            assert count == one-pos
        assert lib.call("bits_unary_pos", source, pos) == (one+1 if one >= 0 else pos)
        for maximum in [0, 1, 3, 7, 8, 15, MASK, max(0, one-pos-1), max(0, one-pos)]:
            allowed = one >= 0 and one-pos <= maximum
            result = lib.call("bits_unary_bounded", source, pos, maximum, ok=allowed)
            if allowed:
                assert result == count
            assert lib.call("bits_unary_bounded_pos", source, pos, maximum) == (one+1 if allowed else pos)


def crc8(data):
    state = 0
    for byte in data:
        state ^= byte
        for _ in range(8):
            state = ((state << 1) ^ (7 if state & 128 else 0)) & 255
    return state


def check_unary_work(tmp, lake):
    # A reader that searches the entire suffix and checks the count at the end
    # produces the same refusal, but exhausts this interpreter budget.
    driver = tmp / "BoundedUnary.lean"
    driver.write_text('''import Vive.Compiler.Load
import Vive.Core.Run
open Vive.Core
def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected bit_reader.vive")
  let p ← Vive.Compiler.load path
  let data := ByteArray.mk (Array.replicate 65536 (0 : UInt8))
  let (report, _) ← IO.ofExcept <| runHostObserved p "bits_unary_bounded"
    [.bytes data, .word 2, .word 3] 256
  unless !report.ok && report.fault.isNone do throw (IO.userError "expected ordinary refusal")
''')
    subprocess.run([lake, "env", "lean", "--run", driver, READER], cwd=ROOT/"core", check=True)


def header(codes, channel, number=b"\x00", extra=b"", variable=False):
    raw = bytes((255, 248 + variable, codes, channel)) + number + extra
    return raw + bytes([crc8(raw)])


def check_framing(lib):
    info = "flac_stream_info"
    head = "flac_frame_header"
    assert lib.info(info, EXAMPLE, 16) == (42, (2, 44100, 16, 4096))
    assert lib.call("flac_total_samples", EXAMPLE) == 1
    for count in [0, 0x800000123, 0xfffffffff]:
        field = ((EXAMPLE[21] & 0xf0) << 32) | count
        stream = EXAMPLE[:21] + field.to_bytes(5, "big") + EXAMPLE[26:]
        assert lib.info(info, stream, 16)[0] == 42
        assert lib.call("flac_total_samples", stream) == count
    lib.call("flac_total_samples", EXAMPLE[:25], ok=False)
    args = (42, 2, 44100, 16, 4096)
    assert lib.info(head, EXAMPLE, 20, *args) == (49, (1, 1, 0, 0, 0))
    assert lib.call("flac_frame_footer", EXAMPLE, 42, 55) == len(EXAMPLE)
    assert lib.call("flac_crc16", b"123456789", 0, 9, 0) == 0xfee8
    for split in range(43, 55):
        prior = lib.call("flac_crc16", EXAMPLE, 42, split, 0)
        assert lib.call("flac_crc16", EXAMPLE, split, 55, prior) == 0xaa9a
    for data in [b"x"+EXAMPLE[1:], EXAMPLE[:7]+b"\x21"+EXAMPLE[8:], EXAMPLE[:41],
                 EXAMPLE[:8]+b"\xff\xff"+EXAMPLE[10:],
                 EXAMPLE[:18]+bytes(8)+EXAMPLE[26:]]:
        lib.info(info, data, 16, ok=False)
    more = EXAMPLE[:4] + b"\0" + EXAMPLE[5:42]
    assert lib.info(info, more+b"\x81\0\0\x03\0\0\0"+EXAMPLE[42:], 16)[0] == 49
    for bad in [b"", b"\x81\0\0\x03\0", b"\xff\0\0\0", b"\x80\0\0\0"]:
        lib.info(info, more + bad, 16, ok=False)
    lib.info(info, EXAMPLE, 16, capacity=15, ok=False)
    lib.info(head, EXAMPLE, 20, *args, capacity=19, ok=False)
    for cutoff in range(42, 49):
        lib.info(head, EXAMPLE[:cutoff], 20, *args, ok=False)
    corrupt = EXAMPLE[:53] + bytes([EXAMPLE[53]^1]) + EXAMPLE[54:]
    lib.call("flac_frame_footer", corrupt, 42, 55, ok=False)
    lib.call("flac_frame_footer", EXAMPLE[:-1], 42, 55, ok=False)

    # Extended rate/block fields follow the complete variable-length number.
    cmd = (0, 2, 44100, 16, 65535)
    for coding, value in [(b"\x7f", 127), (b"\xc2\x80", 128),
                          (b"\xed\xa0\x80", 0xd800), (b"\xf0\x90\x80\x80", 65536),
                          (b"\xf8\x88\x80\x80\x80", 1 << 21),
                          (b"\xfc\x84\x80\x80\x80\x80", 1 << 26),
                          (b"\xfe\xbf\xbf\xbf\xbf\xbf\xbf", (1 << 36)-1)]:
        data = header(0x7d, 0xa8, coding, b"\x01\x00\xac\x44", True)
        assert lib.info(head, data, 20, *cmd) == (
            len(data), (257, 10, 1, value & 0xffffffff, value >> 32))
    for bad in [header(0x09, 0x10), header(0x8f, 0x10), header(0x89, 0xb8),
                header(0x89, 0x19), header(0x89, 0x16), header(0x89, 0),
                header(0x89, 0x18, b"\xc0\x80"), header(0x89, 0x18, b"\xc2\x40"),
                header(0x89, 0x18, b"\xfe\x82\x80\x80\x80\x80\x80"),
                header(0x79, 0x18, extra=b"\xff\xff"), header(0x88, 0x18),
                header(0x89, 0x18)[:-1]+b"\xff"]:
        lib.info(head, bad, 20, *cmd, ok=False)
    for rcode, rate, extra in [(0, 1048575, b""), (12, 25000, b"\x19"),
                               (13, 44100, b"\xac\x44"), (14, 440000, b"\xab\xe0")]:
        data = header(0x60+rcode, 0x08, extra=b"\x06"+extra)
        assert lib.info(head, data, 20, 0, 1, rate, 16, 16) == (len(data), (7,0,0,0,0))


def check_reference(lib, ffmpeg, tmp):
    verify_reference(ffmpeg)
    probe = ffmpeg.with_name("ffprobe")
    frames = 0
    for channels, rate, samples in [(1, 44100, 0), (2, 44100, 1), (1, 8000, 14521),
                                    (2, 44100, 14521), (2, 96000, 14521)]:
        pcm = b"".join(struct.pack("<H", (i*31337) & 0xffff) for i in range(samples*channels))
        target = tmp / f"{channels}-{rate}-{samples}.flac"
        execute([ffmpeg, "-v", "error", "-f", "s16le", "-ar", str(rate), "-ac", str(channels),
                 "-i", "pipe:0", "-c:a", "flac", "-bitexact", target], pcm)
        packets = json.loads(execute([probe, "-v", "error", "-show_packets",
                                     "-show_entries", "packet=pos,size,duration", "-of", "json", target]))["packets"]
        data = target.read_bytes()
        start, (ch, hz, depth, block) = lib.info("flac_stream_info", data, 16)
        assert lib.call("flac_total_samples", data) == samples
        assert (ch, hz, depth) == (channels, rate, 16)
        total = 0
        for frame_no, packet in enumerate(packets):
            size, count = int(packet["size"]), int(packet["duration"])
            assert start == int(packet["pos"])
            first, fields = lib.info("flac_frame_header", data, 20, start, ch, hz, depth, block)
            assert start < first < start + size - 2
            assert fields[0] == count and fields[3] == (total if fields[2] else frame_no)
            start = lib.call("flac_frame_footer", data, start, start + size - 2)
            total += count
            frames += 1
        assert start == len(data) and total == samples
    return frames


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--native", type=Path, default=ROOT/"core/.lake/build/bin/nativeC")
    parser.add_argument("--lake", type=Path, help="also check the bounded unary reader's interpreter work")
    parser.add_argument("--reference", type=Path, help="FLAC-enabled FFmpeg 8.1.1 with sibling ffprobe")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as name:
        tmp = Path(name)
        api = Exports(tmp, args.native.resolve())
        check_bits(api)
        if args.lake:
            check_unary_work(tmp, args.lake.resolve())
        check_framing(api)
        if args.reference:
            print(f"Checked {check_reference(api, args.reference.resolve(), tmp)} FFmpeg packets.")
        print("Bit cursors, signed fields, RFC example, metadata bounds and frame CRCs passed.")

