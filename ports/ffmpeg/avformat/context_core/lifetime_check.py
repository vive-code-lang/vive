"""Compare stream cloning, packet-release callbacks and format destruction in real FFmpeg."""
import argparse
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "upstream"))
from avclient import client_link


def client(build, output, objects):
    command = client_link(build)
    src = (build / "src").resolve()
    i = command.index("ffprobe_g")
    command[i:i + 1] = [output, "-std=c17", "-I", build, "-I", src, "-I", src / "compat/stdbit",
                        HERE / "lifetime_probe.c", *objects]
    subprocess.run(command, cwd=build, check=True)
    return output


def check(stock, candidate, out, objects):
    out.mkdir(exist_ok=True, parents=True)
    original = client(stock, out / "stock-lifetime", ())
    checked = client(stock if objects else candidate, out / "surface-lifetime", objects)
    traces = [subprocess.check_output([binary]) for binary in (original, checked)]
    if traces[0] != traces[1]:
        for tag, trace in zip(("stock", "surface"), traces, strict=True):
            (out / f"{tag}.trace").write_bytes(trace)
        raise ValueError(f"lifetime histories differ; inspect the two traces in {out}")
    (out / "lifetime.trace").write_bytes(traces[0])
    subprocess.run([checked, "partial-tile"], check=True)
    print(f"{traces[0].count(b'case ')} original lifetime histories and "
          f"{traces[0].count(b'release ')} packet release callbacks matched")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--object", action="append", type=Path, default=[])
    args = parser.parse_args()
    check(args.stock.resolve(), args.candidate.resolve(), args.out.resolve(),
          [obj.resolve() for obj in args.object])
