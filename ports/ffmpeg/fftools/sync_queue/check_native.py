"""Compare native sync-queue ownership, sample bytes, timestamps, stream choice and EOF."""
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
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        fixture = work / "queue_fixture.o"
        source = "src/fftools/sync_queue.c"
        target = "fftools/sync_queue.o"
        cc = compile_command(stock, source, target)
        cc[cc.index(source)] = str(HERE / "queue_fixture.c")
        for flag, value in [("-o", fixture), ("-MT", fixture), ("-MF", fixture.with_suffix(".d"))]:
            cc[cc.index(flag) + 1] = str(value)
        subprocess.run(cc, cwd=stock, check=True)

        recipe = compile_command(stock, "libavformat/libavformat.a", "ffmpeg_g")
        executables = []
        for name in ("stock", "candidate"):
            # Link only the selected sync_queue.o from fftools. Both probes use
            # the same real FFmpeg container FIFO, AVPacket and AVFrame libraries.
            cmd = [arg for arg in recipe if not
                   (arg != target and arg.startswith("fftools/") and arg.endswith(".o"))]
            objects = [str(fixture), target]
            if name == "candidate":
                objects = [str(fixture), str(candidate / target),
                           str(candidate / "link/libvive_ffmpeg_sync_queue.a")]
            idx = cmd.index(target)
            cmd[idx:idx + 1] = objects
            exe = work / name
            cmd[cmd.index("-o") + 1] = str(exe)
            subprocess.run(cmd, cwd=stock, check=True)
            executables.append(exe)

        rows = []
        for case in ["packet-order", "packet-limits", "rescale-head", "late-cutoff", "overflow-any", "overflow-stream", "packed-split",
                     "planar-split", "packed-misaligned", "planar-misaligned", "packed-exact", "planar-exact",
                     "packed-join", "planar-join"]:
            outputs = []
            for exe in executables:
                run = subprocess.run([exe, case], cwd=work, capture_output=True)
                if run.returncode:
                    raise RuntimeError((case, exe.name, run.returncode, run.stderr.decode(errors="replace")))
                outputs.append(run.stdout)
            if not outputs[0] or outputs[0] != outputs[1]:
                raise ValueError((case, len(outputs[0]), len(outputs[1])))
            rows.append({"case": case, "stock_exit": 0, "candidate_exit": 0, "compared_bytes": len(outputs[0])})
        return rows


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock_build", type=Path)
    parser.add_argument("candidate_build", type=Path)
    args = parser.parse_args()
    print(json.dumps(check(args.stock_build.resolve(), args.candidate_build.resolve()), indent=2))
