"""Compare public MPEG-4 descriptor readers, trace output and partial stream state."""
import argparse
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "upstream"))
from avclient import client_link


def trace(build, output, objects=()):
    command = client_link(build)
    pos = command.index("ffprobe_g")
    source = (build / "src").resolve()
    command[pos:pos + 1] = [output, "-std=c11", "-I", build, "-I", source,
                           "-I", source / "compat/stdbit", HERE / "probe.c", *objects]
    subprocess.run(command, cwd=build, check=True)
    return subprocess.check_output([output])


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("candidate", type=Path)
    p.add_argument("--object", type=Path, action="append", default=[])
    p.add_argument("--out", type=Path, required=True)
    a = p.parse_args()
    out = a.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    original = trace(a.stock.resolve(), out / "original")
    actual = trace(a.candidate.resolve(), out / "surface", [o.resolve() for o in a.object])
    for label, data in (("stock", original), ("surface", actual)):
        (out / (label + ".log")).write_bytes(data)
    if original != actual:
        at = next((i for i, pair in enumerate(zip(original, actual)) if pair[0] != pair[1]),
                  min(len(original), len(actual)))
        raise ValueError(f"descriptor trace differs at byte {at}")
    print(f"{sum(line.startswith(b'case ') for line in actual.splitlines())} descriptor histories, "
          f"{len(actual)} trace bytes matched")


if __name__ == "__main__":
    main()
