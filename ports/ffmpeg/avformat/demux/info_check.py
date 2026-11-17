"""Compare original stream discovery and the state visible to the next public reads."""
import argparse
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avformat.seek.index_check import client
from avformat.seek.media_check import SAMPLES


def check(stock, candidate, out, samples, objects=()):
    out.mkdir(exist_ok=True, parents=True)
    arms = [client(build, out / (name + "-info"), HERE / "info_probe.c", linked)
            for name, build, linked in (("stock", stock, ()), ("surface", stock if objects else candidate, objects))]
    rows = histories = reads = 0
    calls = [[]] + [[samples / name, str(mode)] for name in SAMPLES for mode in (0, 1, 2, 4)]
    for args in calls:
        pair = [subprocess.run([arm, *args], capture_output=True) for arm in arms]
        a, b = pair
        if a.returncode or b.returncode or a.stdout != b.stdout:
            for name, trace in zip(("stock", "surface"), pair):
                (out / (name + ".diff")).write_bytes(trace.stdout)
            al, bl = a.stdout.splitlines(), b.stdout.splitlines()
            line = next((i for i, zs in enumerate(zip(al, bl)) if zs[0] != zs[1]), min(len(al), len(bl)))
            raise ValueError((args, a.returncode, b.returncode, line, al[line:line+1][0][:210] if line<len(al) else "",
                              bl[line:line+1][0][:210] if line<len(bl) else "", a.stderr[-250:], b.stderr[-250:]))
        rows += len(a.stdout.splitlines())
        histories += a.stdout.count(b"history ")
        reads += a.stdout.count(b"read ")
    print(f"{histories} discovery histories, {len(SAMPLES)} upstream media with four option settings, "
          f"{reads} subsequent packets/errors and {rows} public and internal state records matched stock")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("stock", type=Path)
    cli.add_argument("candidate", type=Path)
    cli.add_argument("--object", action="append", default=[], type=Path)
    cli.add_argument("--out", type=Path, required=True)
    cli.add_argument("--samples", type=Path, required=True)
    a = cli.parse_args()
    check(a.stock.resolve(), a.candidate.resolve(), a.out.resolve(), a.samples.resolve(), [p.resolve() for p in a.object])
