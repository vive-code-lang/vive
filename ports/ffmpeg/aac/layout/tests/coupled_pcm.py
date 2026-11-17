"""Decode AAC-LC streams whose only nonzero coefficients belong to a coupling element."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess


class Bits:
    def __init__(self):
        self.value = ""

    def write(self, *fields):
        self.value += "".join(f"{int(value):0{width}b}" for width, value in fields)

    def align(self):
        self.value += "0" * (-len(self.value) % 8)

    def bytes(self):
        self.align()
        return int(self.value, 2).to_bytes(len(self.value) // 8, "big")


def stream(point, pair, selector, active):
    def frame(first):
        data = Bits()
        if first:
            # AAC-LC, 44.1 kHz. The PCE names a front SCE or CPE and one associated CCE.
            data.write((3, 5), (4, 0), (2, 1), (4, 4), (4, 1), (4, 0), (4, 0),
                       (2, 0), (3, 0), (4, 1), (3, 0), (1, pair), (4, 0), (1, point == 3), (4, 0))
            data.align()
            data.write((8, 0))

        def channel(nonzero):
            # One long window. Spectral codebook 1 can put a single +1 in a four-line band.
            data.write((8, 156), (1, 0), (2, 0), (1, 0), (6, nonzero), (1, 0))
            if nonzero:
                data.write((4, 1), (5, 1), (1, 0))
            data.write((3, 0))  # No pulse, TNS or gain control.
            if nonzero:
                data.write((5, 0x14))

        data.write((3, pair), (4, 0))
        if pair:
            data.write((1, 0))  # Each channel has its own window.
        for _ in range(1 + pair):
            channel(False)
        data.write((3, 2), (4, 0), (1, point == 3), (3, 0), (1, pair), (4, 0))
        if pair:
            data.write((2, selector))
        data.write((1, point == 1), (1, 0), (2, 0))
        channel(active)
        if pair and selector == 3:
            if point != 3:
                data.write((1, 1))  # Common gain across spectral bands.
            data.write((1, 0))  # Second gain has a zero difference.
        data.write((3, 7))
        raw = data.bytes()
        header = Bits()
        header.write((12, 0xfff), (1, 0), (2, 0), (1, 1), (2, 1), (4, 4), (1, 0),
                     (3, 0), (4, 0), (13, len(raw) + 7), (11, 0x7ff), (2, 0))
        return header.bytes() + raw

    return frame(True) + frame(False) * 5


def compare(stock, vive):
    def decode(case):
        point, pair, selector, decoder = case
        fmt = "s32le" if decoder == "aac_fixed" else "f32le"
        args = ["-v", "error", "-f", "aac", "-c:a", decoder, "-i", "pipe:0",
                "-c:a", "pcm_" + fmt, "-f", fmt, "pipe:1"]
        observations = []
        for active in (False, True):
            wire = stream(point, pair, selector, active)
            pcm = [subprocess.run([build / "ffmpeg", *args], input=wire, stdout=subprocess.PIPE,
                                  check=True).stdout for build in (stock, vive)]
            if not pcm[0] or pcm[0] != pcm[1]:
                raise ValueError(f"PCM differs for {case} with active={active}")
            observations.append(pcm[0])
        return decoder, observations[0] != observations[1], sum(map(len, observations))

    cases = [(point, pair, selector, decoder) for point in (0, 1, 3)
             for pair, selector in ((0, 0), (1, 0), (1, 1), (1, 2), (1, 3))
             for decoder in ("aac", "aac_fixed")]
    with ThreadPoolExecutor() as pool:
        results = list(pool.map(decode, cases))
    audible = {decoder: sum(d == decoder and effect for d, effect, _ in results)
               for decoder in ("aac", "aac_fixed")}
    if not all(audible.values()):
        raise ValueError(f"No audible control for {audible}")
    print(f"{2 * len(cases)} coupled streams matched, {sum(n for _, _, n in results)} PCM bytes, "
          f"active/control pairs with distinct PCM {audible}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("vive", type=Path)
    args = parser.parse_args()
    compare(args.stock.resolve(), args.vive.resolve())
