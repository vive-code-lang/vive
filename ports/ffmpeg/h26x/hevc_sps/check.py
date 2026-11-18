"""Compare VUI fields, HRD changes, the bit cursor and decoded planes with stock FFmpeg."""
import argparse
import errno
import random
import re
import struct
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent


def ue(value):
    value = f"{value + 1:b}"
    return "0" * (len(value) - 1) + value


def vui_cases(*, include_truncated=True):
    rng = random.Random(0x265)
    # Cover both stock retry points, cropping policy and all colour conversions.
    for fmt in range(6):
        for chroma in range(4):
            for crop in range(4):
                for signal in ("0", "101111" + "00000001" * 2 + "00000000"):
                    common = "00" + signal + "0" + "011"
                    window = "1" + "".join(ue(i) for i in (1, 2, 3, 4))
                    timing = "1" + f"{1001:032b}{24000:032b}" + "11" + "0"
                    restrict = "1" + "110" + "".join(ue(i) for i in (0, 1, 2, 4, 5))
                    yield chroma, fmt, crop, 0, common + window + timing + restrict + "1"
    if not include_truncated:
        return
    for i in range(300):
        offset = i % 8
        body = "0000010" + "".join(rng.choice("01") for _ in range(rng.randrange(168)))
        yield i % 4, i % 6, i % 4, offset, "0" * offset + body
    # VUI whose next 21 bits look like an invalid display window.
    yield 1, 0, 0, 0, "0000000" + "1" + "0" * 75


def sps_stream(*, chroma=1, depth=8, width=64, height=48, crop=None, layers=1,
               multi=False, ordering=0, buffering=1, reorder=0, cb=3, diff=1,
               tb=2, hierarchy=0, pcm=False, long_refs=False, extensions=False):
    bits = "0000" + (f"{7:03b}" if multi else f"{layers - 1:03b}")
    if not multi:
        # Main profile, general level 90, no per-layer profile or level.
        bits += "1" + "00000001" + "0" * 80 + f"{90:08b}"
        if layers > 1:
            bits += "0" * ((layers - 1) * 2) + "0" * (2 * (9 - layers))
    bits += ue(0)
    if multi:
        bits += "0"
    else:
        bits += ue(chroma) + ("0" if chroma == 3 else "") + ue(width) + ue(height)
        bits += "0" if crop is None else "1" + "".join(ue(x) for x in crop)
        bits += ue(depth - 8) + ue(depth - 8)
    bits += ue(0)
    if not multi:
        bits += str(ordering) + (ue(buffering - 1) + ue(reorder) + ue(0)) * (layers if ordering else 1)
    bits += ue(cb - 3) + ue(diff) + ue(tb - 2) + ue(0) + ue(hierarchy) + ue(hierarchy)
    bits += "001" + str(int(pcm))
    if pcm:
        bits += f"{depth - 1:04b}" * 2 + ue(0) + ue(1) + "0"
    bits += ue(0) + str(int(long_refs))
    if long_refs:
        bits += ue(3) + "000010010001011"
    bits += "110"  # temporal MVP, smoothing and absent VUI
    if extensions:
        # Range and SCC, including two explicitly stored palette entries.
        bits += "110010000" + "110110111" + "11" + ue(3) + ue(1) + "1" + ue(1)
        count = 2 * (1 if chroma == 0 else 3)
        bits += "".join(f"{i + 2:0{depth}b}" for i in range(count)) + "100"
    else:
        bits += "0"
    return bits + "1"


def rbsp_units(sample, kind):
    for nal in re.split(b"\x00\x00\x00?\x01", sample.read_bytes()):
        if len(nal) > 2 and (nal[0] >> 1) & 63 == kind:
            data = nal[2:].replace(b"\x00\x00\x03", b"\x00\x00")
            yield "".join(f"{octet:08b}" for octet in data)


def stored_parameters(samples):
    for sample in samples:
        if sample.suffix in (".hevc", ".bit"):
            for bits in sorted(set(rbsp_units(sample, 33))):
                yield 3, 0, 0, 0, bits


def syntax_cases(samples):
    for chroma in range(4):
        for depth in (8, 9, 10, 11, 12, 16):
            yield 3, 0, 0, 0, sps_stream(chroma=chroma, depth=depth, pcm=True,
                                          long_refs=True, extensions=True)
    for flags in (0, 1, 3, 7, 11, 19, 31):
        for crop in (None, (0, 1, 2, 3), (0, 1024, 0, 0), (0x7fffffff, 1, 0, 0)):
            yield flags, 0, 0, 0, sps_stream(crop=crop)
        for params in (dict(layers=3, ordering=1), dict(layers=4, reorder=5), dict(buffering=17),
                       dict(tb=3), dict(cb=6, diff=2), dict(width=63), dict(hierarchy=8),
                       dict(chroma=0, extensions=True), dict(pcm=True), dict(depth=17)):
            yield flags, 0, 0, 0, sps_stream(**params)
        for layer in (1, 2, 129):
            yield flags, layer, 0, 0, sps_stream(multi=True)
    control = sps_stream(long_refs=True, pcm=True, extensions=True)
    for n in range(len(control) + 1):
        yield 3, 0, 0, 0, control[:n]
        if n < len(control):
            changed = control[:n] + ("0" if control[n] == "1" else "1") + control[n + 1:]
            yield 3, 0, 0, 0, changed
    yield from stored_parameters(samples)


def compare(stock, checked, rows, mode, client="hevc-sps-probe"):
    rows = list(rows)
    wire = bytearray()
    for chroma, fmt, crop, start, bits in rows:
        size = (len(bits) + 7) // 8
        wire += struct.pack(">BBBBH", chroma, fmt, crop, start, len(bits))
        if size:
            wire += int(bits.ljust(size * 8, "0"), 2).to_bytes(size, "big")
    with tempfile.TemporaryFile() as a, tempfile.TemporaryFile() as b:
        for directory, file in ((stock, a), (checked, b)):
            subprocess.run([directory / client, *([mode] if mode else [])],
                           input=wire, stdout=file, check=True)
        width, remainder = divmod(a.tell(), len(rows))
        assert width and remainder == 0 and a.tell() == b.tell()
        a.seek(0)
        b.seek(0)
        accepted = 0
        for n, row in enumerate(rows):
            before, after = a.read(width), b.read(width)
            if before != after:
                diff = next(i for i, (x, y) in enumerate(zip(before, after)) if x != y)
                raise AssertionError((mode, n, row, diff, before[:16].hex(), after[:16].hex()))
            if mode:
                accepted += struct.unpack_from("=i", before)[0] == 0
            if mode == "lifecycle":
                state = struct.unpack("=23i", before)
                assert state[:4] == (0, 0, 1, 1) and state[4] < 0
                assert state[5:10] == (1, 1, -errno.ENOMEM, 1, 1)
                assert state[10:] == (0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1)
        print(f"{client}: {len(rows)} {mode or 'VUI'} inputs matched across all {width} observed bytes per input"
              + (f" ({accepted} accepted)" if mode == "syntax" else ""))


def run(stock, checked, samples):
    unchecked = "hevc-sps-probe-unchecked"
    for directory in (stock, checked):
        subprocess.run(["make", "-f", "Makefile", "-f", HERE / "client.mk", "hevc-sps-probe", unchecked],
                       cwd=directory, check=True)
    compare(stock, checked, vui_cases(), "")
    compare(stock, checked, syntax_cases(samples), "syntax")
    compare(stock, checked, [(0, 0, 0, 0, sps_stream())], "lifecycle")
    compare(stock, checked, vui_cases(include_truncated=False), "", unchecked)
    complete = [(3, 0, 0, 0, sps_stream(chroma=chroma, depth=depth, pcm=True, long_refs=True, extensions=True))
                for chroma in range(4) for depth in (8, 9, 10, 12)]
    compare(stock, checked, [*complete, *stored_parameters(samples)], "syntax", unchecked)
    for sample in samples:
        command = ["-v", "error", "-threads", "1", "-i", sample, "-an", "-f", "framemd5", "-"]
        expect = subprocess.check_output([stock / "ffmpeg", *command])
        actual = subprocess.check_output([checked / "ffmpeg", *command])
        frames = sum(line.startswith(b"0,") for line in actual.splitlines())
        assert actual == expect and frames, sample
        print(f"{sample.name}: {frames} decoded frames matched")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("checked", type=Path)
    p.add_argument("sample", type=Path, nargs="*")
    args = p.parse_args()
    run(args.stock.resolve(), args.checked.resolve(), args.sample)
