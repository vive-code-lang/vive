"""Compare native QuickTime channel atoms, allocation results, stream state and diagnostics."""
import argparse
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "upstream"))
from avclient import client_link


def collect(build, executable, objects=()):
    src = (build / "src").resolve()
    command = client_link(build)
    i = command.index("ffprobe_g")
    command[i:i+1] = [executable, "-std=c11", "-I", build, "-I", src, "-I", src / "compat/stdbit",
                      HERE / "probe.c", *objects]
    subprocess.run(command, cwd=build, check=True)
    return subprocess.check_output([executable])


def compare(stock, candidate, out, objects=()):
    out.mkdir(parents=True, exist_ok=True)
    reference = collect(stock, out / "stock-layouts")
    checked = collect(candidate, out / "surface-layouts", objects)
    if checked != reference:
        old, new = reference.splitlines(), checked.splitlines()
        first = next((i for i, (a, b) in enumerate(zip(old, new)) if a != b), min(len(old), len(new)))
        raise ValueError((first, old[max(0, first-3):first+2], new[max(0, first-3):first+2]))
    rows = reference.splitlines()
    print(f"{sum(line.startswith(b'read ') for line in rows)} input histories and "
          f"{sum(line.startswith(b'write ') for line in rows)} output masks matched stock")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("candidate", type=Path)
    p.add_argument("--out", required=True, type=Path)
    p.add_argument("--object", action="append", type=Path, default=[])
    a = p.parse_args()
    compare(a.stock.resolve(), a.candidate.resolve(), a.out.resolve(), [o.resolve() for o in a.object])
