"""Compare HEVC SEI state transitions and decoded frames against stock FFmpeg."""
import argparse
from dataclasses import dataclass
import json
from pathlib import Path
import random
import re
import struct
import subprocess


HERE = Path(__file__).resolve().parent


def ue(n):
    bits = f"{n + 1:b}"
    return "0" * (len(bits) - 1) + bits


def field(n, width):
    return f"{n:0{width}b}" if width else ""


def as_bytes(bits):
    return int(bits.ljust((len(bits) + 7) // 8 * 8, "0") or "0", 2).to_bytes((len(bits) + 7) // 8, "big")


def extended(n):
    return b"\xff" * (n // 255) + bytes([n % 255])


def message(kind, data):
    return extended(kind) + extended(len(data)) + data


@dataclass
class Case:
    name: str
    body: bytes
    nal: int = 39
    sps: int = 2
    reset: bool = True
    offset: int = 0
    trim: int = 0

    def packet(self):
        data = b"\xa5" * self.offset + self.body
        return struct.pack(">4BI", self.nal | (128 if self.reset else 0), self.sps,
                           self.offset, self.trim, len(data)) + data


def clocks(full=True):
    # Three clocks, two present. Exercise both conditional time formats,
    # clamping out-of-range clock fields and a nonempty 31-bit offset.
    bits = "11" + "0"
    for filled in (full, not full):
        bits += "1" + "1" + field(17, 5) + field(int(filled), 1) + "11" + field(509, 9)
        for value, width in ((63, 6), (62, 6), (31, 5)):
            bits += ("" if filled else "1") + field(value, width)
        bits += field(31, 5) + field(0x71234567, 31)
    return as_bytes(bits)


def displays(precision, distance, count, exponent, shift, *, truncate=False):
    bits = ue(precision) + ("1" + ue(31) if distance else "0") + ue(count - 1)
    for i in range(count):
        bits += ue(i) + ue(31 - i) + field(exponent, 6)
        if truncate:
            break
        for field_index, prec in enumerate((precision, 31) if distance else (precision,)):
            if field_index:
                bits += field(exponent, 6)
            length = max(0, (exponent or 1) + (prec & 255) - 31)
            bits += field((1 << length) - 1, length)
        bits += "1" + field(shift, 10)
    return as_bytes(bits + "1")


def cases():
    out = []
    def add(label, kind, body, **options):
        out.append(Case(label, message(kind, body), **options))
    hashes = bytes(range(48))
    for nal, kind in ((40, 132), (39, 256), (40, 256), (39, 132)):
        for n in (0, 1, 15, 16, 17, 31, 32, 33, 48):
            add(f"hash/{nal}/{kind}/{n}", kind, b"\0" + hashes[:n], nal=nal)
        for header in (b"", b"\x01", b"\x02", b"\xfe"):
            add("hash type", kind, header, nal=nal)
    for ps in range(3):
        for pic in range(16):
            add(f"timing/{ps}/{pic}", 1, bytes([pic << 4]), sps=ps)
    for delta in (0, -1, 1, 255, -8191, 32767, -32768, 32768, -32769):
        add(f"recovery/{delta}", 6, as_bytes(ue(2 * abs(delta) - (delta > 0)) + "10"))
    for count in (0, 1, 15, 16):
        for sps in (0, 2, 15, 16):
            add(f"active/{count}/{sps}", 129, as_bytes("010110" + ue(count) + ue(sps)))
    add("full and partial clocks", 136, clocks())
    add("retain omitted clock fields", 136, clocks(False), reset=False)
    add("zero clocks", 136, b"\x00", reset=False)
    for width, distance, n, exp, shift in ((0, False, 32, 0, 0), (31, True, 1, 62, 1023),
                                          (257, False, 1, 34, 512), (32, False, 1, 1, 10)):
        add(f"display/{width}/{distance}/{n}/{exp}", 176, displays(width, distance, n, exp, shift))
    add("display invalid count", 176, as_bytes(ue(1) + "0" + ue(32)))
    # The high word reaches the local cursor limit before the low word starts.
    # The following message makes a single contiguous 62-bit read differ.
    truncated_width = displays(31, False, 1, 62, 0, truncate=True)
    out.append(Case("wide mantissa at payload boundary",
                    message(176, truncated_width) + message(600, bytes(range(1, 13)))))
    add("display invalid exponent", 176, displays(2, True, 1, 63, 0, truncate=True))
    for exp in (0, 1, 30, 31, 62, 63):
        add("distance exponent", 176, as_bytes(ue(30) + "1" + ue(31) + ue(0) + ue(1) + ue(2)
                                              + field(0, 6) + field(exp, 6) + "1" * 66))
    uuid = bytes.fromhex("00112233445566778899aabbccddeeff")
    multi = (message(129, as_bytes("000000" + ue(0) + ue(15))) + message(1, b"\x70")
             + message(5, uuid + b"vive") + message(5, uuid + b"two")
             + message(144, bytes.fromhex("03e800c8")) + message(147, b"\x12")
             + message(148, bytes(range(8))))
    out.extend((Case("multipayload / nonzero input cursor", multi, offset=3),
                Case("partial final byte", multi + b"\x88", trim=1),
                Case("fields set before framing error", multi + b"\xff"),
                Case("prior complete message then data refusal", multi + message(5, b"short"))))
    for size in (0, 1, 254, 255, 256, 510, 511):
        body = message(512, bytes(size))
        out.append(Case(f"extended length/{size}", body))
        out.append(Case(f"extended length truncated/{size}", body[:-1]))
    # FFmpeg checks accumulation before reading each extension, including the
    # terminal byte. These two headers straddle its signed 32-bit limit.
    extensions = 0x7fffffff // 255
    for nchunks in (extensions - 1, extensions):
        out.append(Case("type accumulator limit", b"\xff" * nchunks + b"\x00\x00"))
    # Oracles read the pinned bitreader, including its zero padding and
    # reads into a following SEI message after a shortened bit payload.
    rng = random.Random(827391)
    for kind in (1, 6, 129, 132, 136, 176, 256):
        for size in range(33):
            p = rng.randbytes(size)
            for tail in (b"", message(600, rng.randbytes(8))):
                out.append(Case(f"short/{kind}/{size}/{bool(tail)}",
                                message(kind, p) + tail, nal=40 if kind == 132 else 39))
    return out


def release_client(build):
    subprocess.run(["make", "-f", "Makefile", "-f", HERE / "probe.mk", "hevc-sei-client"],
                   cwd=build, check=True)
    return build / "hevc-sei-client"


def compare_direct(stock, vive):
    corpus = cases()
    wire = b"".join(c.packet() for c in corpus)
    rows = [subprocess.check_output([release_client(build)], input=wire).splitlines()
            for build in (stock, vive)]
    status = {}
    for case, expected, actual in zip(corpus, *rows, strict=True):
        if expected != actual:
            first = next((i for i, (a, b) in enumerate(zip(expected, actual)) if a != b),
                         min(len(expected), len(actual)))
            raise AssertionError(f"{case.name} input {case.body[:64].hex()} ({len(case.body)} bytes), first difference at {first}: "
                                 f"{expected[first:first+30]!r} / {actual[first:first+30]!r}")
        ret = int(expected.split(None, 1)[0])
        status[ret] = status.get(ret, 0) + 1
    if len(status) < 2 or 1 not in status:
        raise AssertionError(f"expected successful and refused SEI inputs, got {status}")
    return status


def escaped(rbsp):
    out = bytearray()
    zeros = 0
    for b in rbsp:
        if zeros == 2 and b < 4:
            out.append(3)
            zeros = 0
        out.append(b)
        zeros = zeros + 1 if b == 0 else 0
    return bytes(out)


def add_side_data(data):
    start = next(m.start() for m in re.finditer(b"\x00\x00(?:\x00)?\x01(.)", data, re.DOTALL)
                 if ((m[1][0] >> 1) & 63) < 32)
    raw = message(5, bytes(range(16)) + b"Vive SEI") + message(144, bytes.fromhex("03e800c8"))
    return data[:start] + b"\0\0\1\x4e\1" + escaped(raw + b"\x80") + data[start:]


def compare_stream(stock, vive, stream, injected):
    def run(tool, args):
        outputs = [subprocess.check_output([b / tool, "-v", "error", *args], input=stream)
                   for b in (stock, vive)]
        if outputs[0] != outputs[1]:
            raise AssertionError(f"{tool} differs in {len(stream)}-byte stream")
        return outputs[0]
    frames = run("ffmpeg", ["-threads", "1", "-f", "hevc", "-i", "pipe:0", "-map", "0:v:0",
                            "-c:v", "rawvideo", "-bitexact", "-f", "framecrc", "pipe:1"])
    meta = json.loads(run("ffprobe", ["-f", "hevc", "-show_frames", "-of", "json", "pipe:0"]))
    count = sum(row.startswith(b"0,") for row in frames.splitlines())
    if not count or count != len(meta["frames"]):
        raise AssertionError("missing decoded frames")
    if injected and not any(d.get("side_data_type") == "Content light level metadata"
                            for frame in meta["frames"] for d in frame.get("side_data_list", [])):
        raise AssertionError("injected content light metadata did not reach a decoded frame")
    return count


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("vive", type=Path)
    p.add_argument("samples", nargs="+", type=Path, help="HEVC elementary streams from FATE")
    p.add_argument("--report", type=Path)
    a = p.parse_args()
    stock, vive = a.stock.resolve(), a.vive.resolve()
    status = compare_direct(stock, vive)
    result = {"direct_return_codes": status, "decoded_frames": {}}
    for path in a.samples:
        data = path.read_bytes()
        for label, stream in (("original", data), ("injected", add_side_data(data))):
            result["decoded_frames"][f"{path.name}/{label}"] = compare_stream(stock, vive, stream, label == "injected")
    if a.report:
        a.report.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result))


if __name__ == "__main__":
    main()
