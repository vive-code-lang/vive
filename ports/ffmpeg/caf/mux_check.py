"""Compare CAF output errors, packet tables, wire bytes and the native AVIO call trace."""
import argparse
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "upstream"))
from avclient import client_link


def probe(build, exe, objects):
    command = client_link(build)
    pos = command.index("ffprobe_g")
    source = (build / "src").resolve()
    command[pos:pos + 1] = [exe, "-std=c11", "-I", build, "-I", source, "-I", source / "compat/stdbit",
                           HERE / "mux_probe.c", *objects]
    subprocess.run(command, cwd=build, check=True)
    return subprocess.check_output([exe])


def check(stock, candidate, out, objects=()):
    out.mkdir(exist_ok=True, parents=True)
    reference = probe(stock, out / "stock-mux", ())
    received = probe(candidate, out / "surface-mux", objects)
    expect, actual = (data.split(b"case ")[1:] for data in (reference, received))
    assert len(expect) == len(actual) == 136
    for left, right in zip(expect, actual):
        if left != right:
            (out / "reference-case").write_bytes(left)
            (out / "candidate-case").write_bytes(right)
            index = next((i for i, (a, b) in enumerate(zip(left, right)) if a != b), min(len(left), len(right)))
            raise AssertionError((left.splitlines()[0], index, left[index:index+70], right[index:index+70]))
    print(f"{len(expect)} CAF mux callback histories matched, including {reference.count(b'retry ')} allocation retries")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--out", required=True, type=Path)
    parser.add_argument("--object", action="append", type=Path, default=[])
    ns = parser.parse_args()
    check(ns.stock.resolve(), ns.candidate.resolve(), ns.out.resolve(), [p.resolve() for p in ns.object])
