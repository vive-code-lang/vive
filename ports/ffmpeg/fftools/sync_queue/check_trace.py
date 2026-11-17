"""Compare packet data and per-stream state after deterministic mixed queue operations."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from qualify import compile_command


def check(stock, candidate):
    original = (stock / "src").resolve()
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        observations = []
        for name in ("stock", "candidate"):
            unit = original / "fftools/sync_queue.c"
            if name == "candidate":
                unit = candidate / "source/fftools/sync_queue.c"
            obj = work / (name + ".o")
            cc = compile_command(stock, "src/fftools/sync_queue.c", "fftools/sync_queue.o")
            cc[1:1] = ["-I" + str(original / "fftools"), "-I" + str(candidate / "link"), f'-DSYNC_SOURCE="{unit}"']
            cc[cc.index("src/fftools/sync_queue.c")] = str(HERE / "packet_trace.c")
            for flag, value in [("-o", obj), ("-MT", obj), ("-MF", obj.with_suffix(".d"))]:
                cc[cc.index(flag) + 1] = str(value)
            subprocess.run(cc, cwd=stock, check=True)
            link = compile_command(stock, "libavformat/libavformat.a", "ffmpeg_g")
            pos = link.index("fftools/sync_queue.o")
            objects = [str(obj)]
            if name == "candidate":
                objects.append(str(candidate / "link/libvive_ffmpeg_sync_queue.a"))
            link[pos:pos+1] = objects
            link = [arg for arg in link if not (arg.startswith("fftools/") and arg.endswith(".o"))]
            exe = work / name
            link[link.index("-o") + 1] = str(exe)
            subprocess.run(link, cwd=stock, check=True)
            observations.append(subprocess.check_output([exe]).splitlines())
        expected, actual = observations
        if len(expected) != len(actual) or not expected:
            raise ValueError((len(expected), len(actual)))
        for i, (a, b) in enumerate(zip(expected, actual)):
            if a != b:
                raise ValueError((i, a, b))
        return dict(seed_count=96, operations_per_seed=120, compared_rows=len(expected), mismatches=0)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock_build", type=Path)
    p.add_argument("candidate_build", type=Path)
    args = p.parse_args()
    print(json.dumps(check(args.stock_build.resolve(), args.candidate_build.resolve()), indent=2))
