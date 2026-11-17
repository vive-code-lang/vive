"""Compare HEVC parameter-set parsing with a pinned, unmodified FFmpeg build."""
import argparse
import random
import struct
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
RECORD = struct.Struct("=42I")


def ue(value):
    bits = format(value + 1, "b")
    return "0" * (len(bits) - 1) + bits


def fixtures():
    rng = random.Random(239)
    for mode in (0, 1, 2):
        prefix = "" if mode == 0 else "0"
        for neg, pos in ((0, 0), (1, 0), (0, 1), (15, 15), (16, 0), (0, 16), (256, 2)):
            for delta in (1, 2, 32768, 32769):
                tail = "".join(ue(delta - 1) + str(i % 2) for i in range((neg & 255) + pos))
                yield mode, 0, prefix + ue(neg) + ue(pos) + tail
        for _ in range(150):
            neg, pos = rng.randrange(16), rng.randrange(16)
            pairs = [ue(rng.choice((0, 1, 20, 32767, 32768))) + str(rng.randrange(2))
                     for _ in range(neg + pos)]
            yield mode, 0, prefix + ue(neg) + ue(pos) + "".join(pairs)
    for mode in (1, 2):
        for count in (0, 1, 5, 15, 30, 31):
            for index in (1, 3, 4, 256, 257) if mode == 2 else (1,):
                prefix = "1" + (ue(index - 1) if mode == 2 else "")
                for sign in "01":
                    for magnitude in (1, 2, 32768, 32769, 65536):
                        for flags in (["1"] * (count + 1),
                                      [rng.choice(("1", "00", "01")) for _ in range(count + 1)]):
                            yield mode, count, prefix + sign + ue(magnitude - 1) + "".join(flags)


def run(stock, checked, samples):
    cases = list(fixtures())
    # Make the stock reader determine all outcomes after truncation.
    cases += [(mode, count, bits[:point]) for mode, count, bits in cases[::21]
              for point in (0, 1, len(bits) // 2, len(bits) - 1)]
    wire = bytearray()
    for mode, count, bits in cases:
        wire.extend(struct.pack(">BBH", mode, count, len(bits)))
        if bits:
            wire.extend(int(bits.ljust((len(bits) + 7) // 8 * 8, "0"), 2).to_bytes((len(bits) + 7) // 8, "big"))
    observations = []
    for build in (stock, checked):
        subprocess.run(["make", "-f", "Makefile", "-f", HERE / "client.mk", "hevc-rps-client"],
                       cwd=build, check=True)
        data = subprocess.check_output([build / "hevc-rps-client"], input=wire)
        observations.append(list(RECORD.iter_unpack(data)))
    original, candidate = observations
    assert len(original) == len(candidate) == len(cases)
    for i, (a, b) in enumerate(zip(original, candidate)):
        if a != b:
            raise AssertionError((i, cases[i], [(j, x, y) for j, (x, y) in enumerate(zip(a, b)) if x != y]))
    accepted = sum(row[0] == 0 for row in original)
    print(f"{len(cases)} RPS comparisons, {accepted} accepted and {len(cases) - accepted} refused")
    for sample in samples:
        args = ["-v", "error", "-threads", "1", "-i", sample, "-an", "-f", "framemd5", "-"]
        expect = subprocess.check_output([stock / "ffmpeg", *args])
        actual = subprocess.check_output([checked / "ffmpeg", *args])
        assert actual == expect and any(line.startswith(b"0,") for line in actual.splitlines()), sample
        print(f"{sample.name}: {sum(line.startswith(b'0,') for line in actual.splitlines())} decoded frames")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("checked", type=Path)
    p.add_argument("sample", type=Path, nargs="*")
    args = p.parse_args()
    run(args.stock.resolve(), args.checked.resolve(), args.sample)
