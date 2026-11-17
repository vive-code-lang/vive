"""Compare ordered seek indexes, allocation, compaction and AVIO buffer sizing to stock FFmpeg."""
import argparse
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "upstream"))
from avclient import client_link


def client(build, exe, source, objects=()):
    args = client_link(build)
    pos = args.index("ffprobe_g")
    src = (build / "src").resolve()
    args[pos:pos + 1] = [exe, "-std=c17", "-I", build, "-I", src, "-I", src / "compat/stdbit",
                         source, *objects]
    subprocess.run(args, cwd=build, check=True)
    return exe


def check(stock, candidate, out, objects=()):
    out.mkdir(exist_ok=True, parents=True)
    traces = []
    for mode, build, linked in (("stock", stock, ()), ("surface", stock if objects else candidate, objects)):
        exe = client(build, out / (mode + "-index"), HERE / "index_probe.c", linked)
        traces.append(subprocess.check_output([exe]))
    a, b = (trace.splitlines() for trace in traces)
    if a != b:
        for trace, name in zip(traces, ("stock", "surface")):
            (out / (name + ".trace")).write_bytes(trace)
        i = next((i for i, pair in enumerate(zip(a, b)) if pair[0] != pair[1]), min(len(a), len(b)))
        raise ValueError(f"first difference at row {i}: {a[i:i+1]} vs {b[i:i+1]}")
    counts = [sum(line.startswith(marker) for line in a) for marker in (b"s ", b"a ", b"b ")]
    print(f"{counts[0]} flagged timestamp searches, {counts[1]} index mutations and {counts[2]} "
          "buffer configurations matched, including allocation failure and cross-stream clocks")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--out", required=True, type=Path)
    parser.add_argument("--object", action="append", default=[], type=Path)
    args = parser.parse_args()
    check(args.stock.resolve(), args.candidate.resolve(), args.out.resolve(), [x.resolve() for x in args.object])
