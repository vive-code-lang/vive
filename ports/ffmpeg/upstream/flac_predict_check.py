"""Compare FLAC streams that distinguish current and legacy LPC arithmetic."""
import argparse
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from flac_check import crc, footer, stream_for


def signed(value, bits):
    sign = 1 << (bits - 1)
    return ((value + sign) & (2 * sign - 1)) - sign


def pack(fields):
    word = length = 0
    for value, width in fields:
        word = (word << width) | (value & ((1 << width) - 1))
        length += width
    return (word << (-length % 8)).to_bytes((length + 7) // 8, "big")


def lpc(warm, tail, bps, legacy):
    coeffs = [15000, 15001, 14999, 15000, 14997, 15003, 14998, 15002]
    shift = 15
    samples = [*warm, *tail]
    residuals = []
    for i in range(len(warm), len(samples)):
        dot = sum(c * samples[i - j - 1] for j, c in enumerate(coeffs))
        pred = (signed(dot, 32) if legacy else dot) >> shift
        residuals.append(samples[i] - pred)
    width = max(abs(x).bit_length() + 1 for x in residuals)
    fields = [(2 * (31 + len(coeffs)), 8), *((x, bps) for x in warm),
              (14, 4), (shift, 5), *((c, 15) for c in coeffs), (0, 6),
              (15, 4), (width, 5), *((x, width) for x in residuals)]
    return pack(fields), samples


def vectors():
    tail = [-17311, -13991, 11023, 17009, -25003, 30709, 89, 13001]
    sub, pcm = lpc([32760] * 8, tail, 16, False)
    yield "modern-wide", 16, sub, pcm, (False,)
    # Several initial predictions are valid in both widths before the first
    # wrapped multiply. Autodetection must recover the earlier residuals.
    sub, pcm = lpc([1000] * 8, [9000, 18000, 26000, 30001, 31001, 32001, 31009, *tail], 16, True)
    yield "legacy-late-wrap", 16, sub, pcm, (False, True)
    sub, pcm = lpc([200019] * 8, tail, 24, False)
    yield "wide-24", 24, sub, pcm, (False, True)
    # libavcodec delivers even an out-of-precision fixed predictor modulo the
    # destination sample width. These residuals cross the signed 16-bit edge.
    sub = pack([(18, 8), (32764, 16), (0, 6), (15, 4), (4, 5), *[(5, 4)] * 15])
    yield "fixed-overflow", 16, sub, [signed(32764 + 5 * i, 16) for i in range(16)], (False, True)


def stream(subframe, count, bits):
    depth_code = {16: 4, 24: 6}[bits]
    header = bytes([255, 248, 0x60, depth_code << 1, 0, count - 1])
    body = header + bytes([crc(header, 8, 7)]) + subframe
    return stream_for(footer(body), count, 1, bps=bits)


def decode_result(exe, source, bits, buggy):
    fmt = f"s{bits}le"
    args = [exe, "-v", "error", "-xerror", "-threads", "1", "-use_buggy_lpc", str(int(buggy)),
            "-f", "flac", "-i", "pipe:0", "-c:a", "pcm_" + fmt, "-f", fmt, "pipe:1"]
    return subprocess.run(args, input=source, capture_output=True)


def decode(exe, source, bits, buggy):
    result = decode_result(exe, source, bits, buggy)
    result.check_returncode()
    return result.stdout


def check_rice_escapes(stock, checked):
    rows = []
    for k in (24, 25, 27, 29, 30):
        terminal = (0xffffffff >> k) + 1
        for q in (terminal - 1, terminal, terminal + 1):
            fields = [(16, 8), (1, 2), (0, 4), (k, 5)]
            samples = []
            for i in range(16):
                bit = i & 1
                fields.extend(((1, q + 1), (bit, 1 if q == terminal else k)))
                folded = 1 + bit if q == terminal else (q << k) | bit
                samples.append(signed((folded >> 1) ^ -(folded & 1), 16))
            source = stream(pack(fields), len(samples), 16)
            ref, got = (decode_result(exe, source, 16, False) for exe in (stock, checked))
            assert (got.returncode, got.stdout) == (ref.returncode, ref.stdout), (k, q)
            assert (ref.returncode == 0) == (q <= terminal), (k, q)
            if q <= terminal:
                assert ref.stdout == b"".join(sample.to_bytes(2, "little", signed=True) for sample in samples)
            rows.append(dict(parameter=k, quotient=q, decoded=q <= terminal))
    return rows


def check(stock, checked):
    rows = []
    for name, bits, subframe, pcm, exact_modes in vectors():
        source = stream(subframe, len(pcm), bits)
        expected = b"".join(x.to_bytes(bits // 8, "little", signed=True) for x in pcm)
        for buggy in (False, True):
            reference = decode(stock, source, bits, buggy)
            if buggy in exact_modes:
                assert reference == expected, (name, buggy)
            else:
                assert reference != expected, (name, buggy, "legacy arithmetic did not change output")
            assert decode(checked, source, bits, buggy) == reference, (name, buggy)
            rows.append(dict(stream=name, use_buggy_lpc=buggy, samples=len(pcm)))
    return rows


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("checked", type=Path)
    args = parser.parse_args()
    print(f"{len(check(args.stock, args.checked))} predictor and {len(check_rice_escapes(args.stock, args.checked))} Rice comparisons passed")
