"""Compare the linked FFmpeg H.264 parameter-set APIs, state and reference graph."""
import argparse
from collections import Counter
from contextlib import ExitStack
from dataclasses import dataclass
from pathlib import Path
import random
import re
import struct
import subprocess

HERE = Path(__file__).resolve().parent
PREFIX = re.compile(rb"\x00\x00+\x01")


def ue(value):
    word = f"{value + 1:b}"
    return "0" * (len(word) - 1) + word


def se(value):
    return ue(-2 * value if value <= 0 else 2 * value - 1)


def matrices(count, seed):
    # Per matrix choose predicted, JVT default, an explicitly coded diagonal
    # scan, or a constant remainder after nextScale becomes zero.
    result = ""
    for i in range(count):
        mode = (i + seed) % 4
        if mode == 0:
            result += "0"
        elif mode == 1:
            result += "1" + se(-8)
        elif mode == 2:
            result += "1" + "".join(se((j % 5) - 2) for j in range(16 if i < 6 else 64))
        else:
            result += "1" + se(1 + i) + se(-9 - i)
    return result


def hrd(count):
    return (ue(count - 1) + "01011011" +
            "".join(ue(i * 717) + ue(i * 77 + 2) + str(i & 1) for i in range(count)) +
            "11000001110000011011")


def vui(cpb):
    common = "1" + "11111111" + f"{4:016b}{3:016b}" + "10" + "1" + "10111" + "00000001" * 3
    timing = "1" + f"{1001:032b}{60000:032b}" + "1"
    return (common + "1" + ue(2) + ue(5) + timing + "1" + hrd(cpb) + "1" + hrd(2)
            + "0111" + "".join(ue(i) for i in (1, 2, 12, 11, 3, 7)))


def sps(*, sid=0, profile=100, level=40, chroma=1, depth=8, matrix=None,
        poc=0, refs=3, log_frame=1, width=19, height=9, frame=1, crop=(), extra="",
        constraints=0, bypass=0):
    bits = f"{profile:08b}{constraints:08b}{level:08b}" + ue(sid)
    if profile in (100, 110, 122, 244, 44, 83, 86, 118, 128, 138, 144):
        bits += ue(chroma) + ("0" if chroma == 3 else "") + ue(depth - 8) * 2 + str(bypass)
        bits += "0" if matrix is None else "1" + matrices(12 if chroma == 3 else 8, matrix)
    bits += ue(log_frame) + ue(poc)
    if poc == 0:
        bits += ue(2)
    elif poc == 1:
        bits += "0" + se(-913) + se(512) + ue(3) + se(2) + se(-262143) + se(29)
    bits += ue(refs) + "1" + ue(width - 1) + ue(height - 1) + str(frame)
    bits += ("1" if not frame else "") + "1"
    bits += ("1" + "".join(ue(i) for i in crop)) if crop else "0"
    return bits + ("1" + extra if extra else "0")


def pps(*, pid=0, sid=0, refs=3, groups=1, offset=-2, other=None, eight=0,
        chroma=1, matrix=None):
    bits = ue(pid) + ue(sid) + "11" + ue(groups - 1)
    if groups > 1:
        bits += ue(2)
    bits += ue(refs - 1) + ue(1) + "110" + se(-3) + se(2) + se(offset) + "111"
    if other is not None:
        bits += str(eight) + ("0" if matrix is None else "1" + matrices(
            6 + ((6 if chroma == 3 else 2) if eight else 0), matrix)) + se(other)
    return bits


@dataclass
class Case:
    label: str
    op: int
    data: bytes = b""
    bits: int = 0
    start: int = 0
    arg: int = 0
    flags: int = 0
    slot: int = 0
    accepted: bool | None = None

    def encode(self):
        return struct.pack("=7i", self.op, len(self.data), self.bits, self.start,
                           self.arg, self.flags, self.slot) + self.data


def unit(label, op, syntax, *, start=0, cut=0, flags=0, ignore=0, trailer=0, accepted=None):
    source = "0" * start + syntax
    size = (len(source) + 7) // 8
    data = int(source.ljust(size * 8, "0") or "0", 2).to_bytes(size, "big") + b"\0" * trailer
    bits = len(source) - cut + 8 * trailer
    return Case(label, op, data, bits, start, ignore if op == 7 else bits, flags, accepted=accepted)


def directed():
    first = sps()
    yield unit("create SPS", 7, first, accepted=True)
    yield unit("reuse SPS", 7, first, accepted=True)
    yield unit("create PPS", 8, pps(), accepted=True)
    yield Case("activate PPS", 1)
    yield Case("retain SPS", 2)
    yield Case("retain PPS", 3)
    yield unit("replace SPS with active old PPS", 7, sps(depth=10, matrix=1), accepted=True)
    yield unit("replace PPS", 8, pps(eight=1, other=4, matrix=2), accepted=True)
    yield unit("identical PPS still replaces", 8, pps(eight=1, other=4, matrix=2), accepted=True)
    yield unit("refused SPS allocation", 7, first, flags=8, accepted=False)
    yield unit("refused PPS allocation", 8, pps(), flags=8, accepted=False)
    yield Case("clear lists while external refs live", 4)
    yield Case("release final external refs", 5)
    for profile in (66, 77, 88, 100, 110, 122, 244, 44, 83, 86, 118, 128, 138, 144):
        for depth in (8, 9, 10, 11, 12, 13, 14):
            chroma = depth % 4
            yield unit(f"profile {profile} {depth}-bit", 7, sps(
                profile=profile, depth=depth, chroma=chroma, poc=depth % 3, frame=depth % 2,
                crop=(1, 2, 1, 0), matrix=depth, bypass=1, constraints=0x40), flags=16,
                accepted=True)
            yield unit(f"PPS at {profile} {depth}-bit", 8, pps(eight=1, chroma=chroma, matrix=depth,
                       other=7), flags=16, accepted=profile in (66, 77, 88) or depth not in (11, 13))
    for cpb in (1, 2, 31, 32, 36):
        yield unit(f"HRD {cpb} CPBs", 7, sps(extra=vui(cpb)), accepted=cpb <= 32)
    # FFmpeg's nine-bit Golomb table aliases the encoding of 32 to 31.
    yield unit("aliased SPS id", 7, sps(sid=32), accepted=True)
    for args in ({"sid": 35}, {"depth": 15}, {"log_frame": 13}, {"poc": 3}, {"refs": 17},
                 {"chroma": 4}, {"crop": (700, 1, 1, 1)}):
        yield unit(f"invalid SPS {args}", 7, sps(**args), accepted=False)
    for args in ({"pid": 256}, {"sid": 24}, {"refs": 33}, {"groups": 2},
                 {"offset": -13}, {"other": 13}):
        yield unit(f"invalid PPS {args}", 8, pps(**args), accepted=False)
    for flags in (0, 1, 2, 4, 7, 16):
        yield unit(f"crop and DPB policy {flags}", 7, sps(refs=0, crop=(1200, 2, 1, 0)),
                   flags=flags, accepted=bool(flags & 1))
    yield unit("maximum SPS id", 7, sps(sid=31, depth=14, chroma=3), accepted=True)
    yield unit("maximum PPS id", 8, pps(pid=255, sid=31, chroma=3, other=-12, eight=1, matrix=1),
               accepted=True)
    yield unit("oversized SPS", 7, first, trailer=4113, accepted=True)
    yield unit("oversized PPS", 8, pps(other=-2), trailer=4121, accepted=True)
    yield Case("clear isolated examples", 4)
    rng = random.Random(26481)
    for kind, syntax in [(7, sps(matrix=3, extra=vui(3))), (8, pps(eight=1, other=3, matrix=0))]:
        if kind == 8:
            yield unit("SPS for damaged PPS", 7, first, accepted=True)
        for i in range(150):
            start = i % 8
            cut = rng.randrange(len(syntax))
            # A bit-length-limited GetBitContext can still read its physical
            # last byte. Exercise nonzero unused bits and retained padding.
            variant = list(syntax)
            for _ in range(i % 5):
                off = rng.randrange(len(variant))
                variant[off] = "0" if variant[off] == "1" else "1"
            yield unit(f"damaged {kind} {i}", kind, "".join(variant), start=start, cut=cut,
                       ignore=i % 2, flags=i % 8)
    yield Case("clear damage state", 4)


def stream_cases(samples):
    # Preserve each file's parameter history. NAL headers and stop bits stay
    # in backing storage while the decoder starts after the eight-bit header.
    for path in sorted(samples):
        seen = set()
        for nal in PREFIX.split(path.read_bytes())[1:]:
            if not nal or (kind := nal[0] & 31) not in (7, 8):
                continue
            raw = nal.replace(b"\0\0\3", b"\0\0").rstrip(b"\0")
            if len(raw) < 2 or raw in seen:
                continue
            seen.add(raw)
            bits = len(raw) * 8 - (raw[-1] & -raw[-1]).bit_length()
            yield Case(f"{path.name} NAL {kind}/{len(seen)}", kind, raw, bits, 8,
                       1 if kind == 7 else bits)
        if seen:
            yield Case(f"close {path.name}", 4)


def receive(pipe):
    result = []
    while True:
        header = pipe.read(8)
        if len(header) != 8:
            raise RuntimeError("parameter-set probe closed unexpectedly")
        tag, count = struct.unpack("=II", header)
        if tag == 0:
            return result
        data = pipe.read(count)
        if len(data) != count:
            raise RuntimeError("parameter-set snapshot was truncated")
        result.append((tag, data))


def compare(stock, candidate, samples):
    for build in dict.fromkeys((stock, candidate)):
        subprocess.run(["make", "-s", "-f", "Makefile", "-f", HERE / "probe.mk", "avc-ps-probe"],
                       cwd=build, check=True)
    outcomes = Counter()
    with ExitStack() as stack:
        workers = [stack.enter_context(subprocess.Popen([path / "avc-ps-probe"], stdin=subprocess.PIPE,
                     stdout=subprocess.PIPE)) for path in (stock, candidate)]
        for case in (*directed(), *stream_cases(samples)):
            for worker in workers:
                worker.stdin.write(case.encode())
                worker.stdin.flush()
            old, new = (receive(w.stdout) for w in workers)
            if old != new:
                different = next((i for i, (a, b) in enumerate(zip(old, new)) if a != b),
                                 min(len(old), len(new)))
                def describe(rows):
                    if different == len(rows):
                        return "no block"
                    tag, data = rows[different]
                    if tag >= 100:
                        return f"log {tag-100} {data!r}"
                    peer = next((r[different][1] for r in (old, new)
                                 if len(r) > different and r[different][1] != data), b"")
                    offset = next((i for i, (a, b) in enumerate(zip(data, peer)) if a != b),
                                  min(len(data), len(peer)))
                    return f"tag {tag} offset {offset}: {data[offset:offset+16].hex()}"
                raise AssertionError(f"{case.label}: stock {describe(old)}; candidate {describe(new)}")
            slots = next(data for tag, data in old if tag == 1)
            status, cursor = struct.unpack_from("=ii", slots)
            if case.accepted is not None and (status >= 0) != case.accepted:
                raise AssertionError(f"{case.label}: fixture returned {status} at {cursor}")
            outcomes[('SPS' if case.op == 7 else 'PPS' if case.op == 8 else 'lifetime',
                      'accepted' if status >= 0 else 'refused')] += 1
        for worker in workers:
            worker.stdin.close()
            if worker.wait():
                raise RuntimeError("parameter-set probe failed")
    print(f"{sum(outcomes.values())} parameter-set transitions match: {dict(outcomes)}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--samples", type=Path, help="upstream FATE h264-conformance directory")
    args = parser.parse_args()
    samples = list((HERE.parents[1] / "h264_pred_streams").glob("*.h264"))
    if args.samples:
        samples.extend(p for p in args.samples.iterdir() if p.is_file() and p.name != "md5sum")
    compare(args.stock.resolve(), args.candidate.resolve(), samples)
