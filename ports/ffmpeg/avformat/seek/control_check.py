"""Compare public seek dispatch, packet scanning, queue state and aliased interval scaling."""
import argparse
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "upstream"))
from avclient import client_link


def run(build, target, objects):
    cmd = client_link(build)
    i = cmd.index("ffprobe_g")
    src = (build / "src").resolve()
    cmd[i:i + 1] = [target, "-std=c17", "-I", build, "-I", src, "-I", src / "compat/stdbit",
                    HERE / "control_probe.c", *objects]
    subprocess.run(cmd, cwd=build, check=True)
    with target.with_suffix(".trace").open("wb") as trace, target.with_suffix(".log").open("wb") as log:
        subprocess.run([target], stdout=trace, stderr=log, check=True)
    return target.with_suffix(".trace").read_bytes(), target.with_suffix(".log").read_bytes()


def check(stock, candidate, out, objects):
    out.mkdir(parents=True, exist_ok=True)
    a, log = run(stock, out / "stock-control", [])
    b, candidate_log = run(candidate, out / "surface-control", objects)
    if a != b:
        for x, y in zip(a.splitlines(), b.splitlines()):
            if x != y:
                raise ValueError(f"seek control differs\nstock {x!r}\nVive  {y!r}")
        raise ValueError(f"seek control trace length differs: {len(a)} vs {len(b)}")
    if log != candidate_log:
        raise ValueError(f"seek error reporting differs; see {out}")
    lines = a.splitlines()
    print(f"{sum(not l.startswith(b'interval ') for l in lines)} public seek/flush histories and "
          f"{sum(l.startswith(b'interval ') for l in lines)} interval histories matched")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--object", type=Path, action="append", default=[])
    args = parser.parse_args()
    check(args.stock.resolve(), args.candidate.resolve(), args.out.resolve(),
          [p.resolve() for p in args.object])
