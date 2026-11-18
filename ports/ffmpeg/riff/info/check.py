"""Compare RIFF INFO metadata, reentrant AVIO, tag padding and failed reads/writes."""
import argparse
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "upstream"))
from avclient import client_link


def run(build, target, objects):
    src = (build / "src").resolve()
    link = client_link(build)
    i = link.index("ffprobe_g")
    link[i:i+1] = [target, "-std=c11", "-I", build, "-I", src, "-I", src / "compat/stdbit",
                   HERE / "probe.c", *objects]
    subprocess.run(link, cwd=build, check=True)
    return subprocess.check_output([target])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--object", type=Path, action="append", default=[])
    parser.add_argument("--out", required=True, type=Path)
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(exist_ok=True, parents=True)
    ref = run(args.stock.resolve(), out / "stock", [])
    actual = run(args.candidate.resolve(), out / "surface", [p.resolve() for p in args.object])
    (out / "stock.trace").write_bytes(ref)
    (out / "surface.trace").write_bytes(actual)
    if ref != actual:
        i = next((i for i, p in enumerate(zip(ref, actual)) if p[0] != p[1]), min(len(actual), len(ref)))
        raise ValueError(f"RIFF INFO trace differs at byte {i}")
    print(f"{sum(row.startswith(b'R ') for row in ref.splitlines())} input and "
          f"{sum(row.startswith(b'W ') for row in ref.splitlines())} output histories matched, {len(ref)} bytes")
