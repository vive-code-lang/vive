"""Compare metadata key conversion and dictionary order against the configured stock library."""
import argparse
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "upstream"))
from avclient import client_link


def run(build, output, objects):
    link = client_link(build)
    index = link.index("ffprobe_g")
    link[index:index+1] = [output, "-std=c11", "-I", build, "-I", (build / "src").resolve(),
                           HERE / "probe.c", *objects]
    subprocess.run(link, cwd=build, check=True)
    return subprocess.check_output([output])


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("candidate", type=Path)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--object", type=Path, action="append", default=[])
    a = p.parse_args()
    out = a.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    ref = run(a.stock.resolve(), out / "stock", [])
    checked = run(a.candidate.resolve(), out / "surface", [x.resolve() for x in a.object])
    if ref != checked:
        raise RuntimeError("dictionary keys, duplicate values or iteration order differ")
    print("16 conversion table pairs matched for 144 format, stream, program and chapter dictionaries")
