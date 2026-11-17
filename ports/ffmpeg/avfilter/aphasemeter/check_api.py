"""Check phase metadata, retained input/pictures and detector teardown on the registered filter."""
import argparse
from pathlib import Path
import subprocess
import tempfile

from upstream.api_client import build_test_client


def observe(exe, directory):
    probe = build_test_client(exe.resolve().parent, Path(__file__).with_name("held.c"), directory/"phase-graph")
    return subprocess.check_output([probe]).decode().splitlines()


def compare_held(stock, selected):
    with tempfile.TemporaryDirectory() as tmp:
        a,b = (observe(exe,Path(tmp)) for exe in (stock,selected))
    if a != b:
        i = next((i for i,(x,y) in enumerate(zip(a,b)) if x!=y),min(len(a),len(b)))
        case = next((line for line in reversed(a[:i+1]) if line.startswith("case ")), "")
        raise ValueError(f"{case}, observation {i}: {a[i:i+1]} / {b[i:i+1]}")
    counts = [sum(line.startswith(label) for line in a) for label in ("audio ", "video ", "event ", "teardown ")]
    if not all(counts) or not all(any(line.startswith("teardown "+e) for line in a)
                                  for e in ("mono_end", "out_phase_end")):
        raise ValueError("the graph did not expose both detectors through teardown")
    print(f"aphasemeter API: {counts[0]} exact audio/metadata records, {counts[1]} retained-picture/PTS records, "
          f"{counts[2]} detector events and {counts[3]} teardown reports across four rounding modes")


if __name__ == "__main__":
    args=argparse.ArgumentParser(description=__doc__)
    args.add_argument("stock",type=Path)
    args.add_argument("selected",type=Path)
    pair=args.parse_args()
    compare_held(pair.stock,pair.selected)
