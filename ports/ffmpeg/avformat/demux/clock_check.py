"""Exercise timestamp wrapping, program propagation, packet queue ownership and format callbacks."""
import argparse
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avformat.seek.index_check import client


def check(stock, candidate, out, objects=()):
    out.mkdir(exist_ok=True, parents=True)
    traces = []
    for name, build, linked in (("stock", stock, ()), ("surface", stock if objects else candidate, objects)):
        program = client(build, out / (name + "-clock"), HERE / "clock_probe.c", linked)
        traces.append(subprocess.check_output([program]))
    if traces[0] != traces[1]:
        for name, data in zip(("stock", "surface"), traces):
            (out / (name + ".trace")).write_bytes(data)
        a, b = [trace.splitlines() for trace in traces]
        line = next((i for i, pair in enumerate(zip(a, b)) if pair[0] != pair[1]), min(len(a), len(b)))
        raise ValueError((line, a[line:line + 1], b[line:line + 1]))
    cases, histories, callbacks, packets = (traces[0].count(tag) for tag in
            (b"wrap ", b"history ", b"callback ", b"packet "))
    print(f"{cases} timestamp wraps, {histories} program/queue histories, {callbacks} format callbacks "
          f"and {packets} packet outcomes matched stock, including allocation refusals and wall-clock time")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("stock", type=Path)
    cli.add_argument("candidate", type=Path)
    cli.add_argument("--object", action="append", default=[], type=Path)
    cli.add_argument("--out", required=True, type=Path)
    args = cli.parse_args()
    check(args.stock.resolve(), args.candidate.resolve(), args.out.resolve(), [p.resolve() for p in args.object])
