"""Compare direct plane transfers, floating gray and the final packed row footprint."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from swscale.registered.check import probe, run


def cases():
    pairs = [(fmt, fmt) for fmt in ("rgb24", "rgba", "rgb565le", "gray", "yuv420p",
                                    "yuyv422", "monob", "gbrp")]
    pairs += [("gray", "grayf32le"), ("grayf32le", "gray"), ("yuv410p", "yuva420p"),
              ("yuv410p", "yuv420p"), ("yuva420p", "nv12"), ("yuv420p", "nv21")]
    for src, dst in pairs:
        for w, h in ((5, 8), (17, 12), (32, 16)):
            for si, di in ((0, 0), (15, 0), (0, 15), (5, 10)):
                for split, bottom in ((0, 0), (4, 0), (4, 1)):
                    yield src, dst, w, h, si, di, 32, split, bottom, w, h, 16


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock", type=Path, required=True)
    parser.add_argument("--vive", type=Path, required=True)
    parser.add_argument("--link", type=Path, required=True)
    parser.add_argument("--cc", default="clang")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="sws-plane-") as temp:
        exes = [Path(temp) / n for n in ("stock", "surface")]
        builds = [(args.stock.resolve(), None), (args.vive.resolve(), args.link.resolve())]
        for exe, (build, link) in zip(exes, builds):
            probe(build, exe, args.cc, link)
        result = run(*exes, cases, backed=True)
        for exe, (build, link) in zip(exes, builds):
            probe(build, exe, args.cc, link, HERE / "probe.c")
        signals = checked = float_modes = 0
        for cpu in ("0", "1"):
            expected, actual = (subprocess.check_output([exe, cpu, "float"]) for exe in exes)
            if expected != actual:
                raise ValueError(f"gray sample or floating exceptions differed, CPU {cpu}: "
                                 f"{expected.hex()} vs {actual.hex()}")
            float_modes += 8
            for field in ("source", "target"):
                for signs in range(4):
                    spec = [cpu, field, str(signs)]
                    status = subprocess.run([exes[0], *spec]).returncode
                    if status not in (0, 3, 77):
                        raise RuntimeError(f"unrelated stock failure {status} for {spec}")
                    signals += status == 77
                    subprocess.run([exes[1], *spec], check=True)
                    checked += 1
        print(json.dumps({**result, "floating_mode_and_flags": float_modes,
                          "guarded_raw_calls": checked, "stock_guard_faults": signals}, indent=2))
