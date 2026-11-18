"""Compare public raw and frame-backed endian conversion with independent signed plane bounds."""
import argparse
import itertools
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from swscale.registered.check import probe


def cases():
    for fmt, lanes, unit in (("rgb565", 1, 2), ("gbrpf32", 1, 4), ("rgb48", 3, 2)):
        for w, h in ((7, 3), (13, 4)):
            active = w * lanes * unit
            for si, di in itertools.product((1, -1), repeat=2):
                sp, dp = si * (active + 8 * unit), di * (active + 6 * unit)
                for offset in (2048, unit, -unit, 0):
                    for api in (0, 1, 2):
                        # The raw API communicates no extent beyond the visible span.
                        for sr, dr in (((0, 0),) if api == 0 else ((0, 0), (5, 13), (32, 32))):
                            yield fmt + "le", fmt + "be", w, h, unit, sp, dp, offset, api, sr, dr, active


def model(case, padded=False):
    _, _, _, h, unit, sp, dp, delta, _, sr, dr, active = case
    src, dst = 64, 64 + delta
    in_end = src + (h - 1) * abs(sp) + active + sr
    out_end = dst + (h - 1) * abs(dp) + active + dr
    memory = bytearray((17 * i + 111 * (i >> 3) + 9) & 255 for i in range(4096))
    for y in range(h):
        a = src + (y if sp > 0 else h - y - 1) * abs(sp)
        b = dst + (y if dp > 0 else h - y - 1) * abs(dp)
        for x in range(0, min(abs(sp), abs(dp)), unit):
            pos, target = a + x, b + x
            if padded or (pos + unit <= in_end and target + unit <= out_end):
                memory[target:target+unit] = memory[pos:pos+unit][::-1]
    return memory


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "vive", "link"):
        p.add_argument("--" + name, type=Path, required=True)
    p.add_argument("--cc", default="clang")
    a = p.parse_args()
    cells = list(cases())
    request = "".join(" ".join(map(str, c[:-1])) + "\n" for c in cells).encode()
    with TemporaryDirectory(prefix="sws-layout-swap-") as work:
        paths = []
        for tag, build, link in (("stock", a.stock, None), ("vive", a.vive, a.link)):
            exe = Path(work) / tag
            probe(build, exe, a.cc, link, HERE / "swap_probe.c")
            paths.append(exe)
        for cpu in ("0", "1"):
            stock, checked = [subprocess.check_output([exe, cpu], input=request) for exe in paths]
            differing = 0
            for i, cell in enumerate(cells):
                original, actual = [data[4096*i:4096*(i+1)] for data in (stock, checked)]
                wanted = model(cell)
                if original != model(cell, padded=True):
                    raise ValueError(f"stock swap order differs from byte oracle at {cell}")
                if actual != wanted:
                    byte = next(j for j in range(len(actual)) if actual[j] != wanted[j])
                    raise ValueError(f"{cell} at byte {byte}: stock {original[byte]}, checked {actual[byte]}, expected {wanted[byte]}")
                differing += original != actual
            print(f"CPU {cpu}: {len(cells)} exact allocations, {differing} original writes "
                  "outside a complete supplied word", flush=True)


if __name__ == "__main__":
    main()
