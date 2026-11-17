"""Compare H.264 decoder row callbacks, pixels, packet results and damage diagnostics."""
import argparse
from filecmp import cmp
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path.insert(0, str(PORT / "h264_entropy"))
from stock_check import dry_command


def client(build, out):
    cmd = dry_command(build, "libavcodec/libavcodec.a", "ffmpeg_g", " -o ffmpeg_g ")
    obj = out.with_suffix(".o")
    subprocess.run([cmd[0], "-std=c17", "-O2", "-I", build, "-I", build / "src",
                    "-c", HERE / "probe_client.c", "-o", obj], check=True)
    cmd = [v for v in cmd if not v.startswith("fftools/")]
    cmd[cmd.index("-o") + 1] = str(out)
    cmd.insert(cmd.index("-lavformat"), str(obj))
    subprocess.run(cmd, cwd=build, check=True)
    return out


def check(stock, candidate, streams, work):
    sys.path.insert(0, str(PORT))
    from h264_nal_check import pcm_fixture
    verify = [client(stock, work / "stock"), client(candidate, work / "candidate")]
    literal, expected = pcm_fixture()
    intact = work / "literal.h264"
    intact.write_bytes(literal)
    short = work / "short-pcm.h264"
    short.write_bytes(literal[:-128])
    streams = [intact, short, *(streams or [PORT / "results/h264-idct/streams/baseline.h264",
                PORT / "results/h264-idct/streams/high.h264",
                PORT / "h264_entropy/fixtures/yuv422p10le-field.h264",
                PORT / "h264_pred_streams/mbaff420-top.h264"])]
    for source in streams:
        for errors in (0, 8, 4 | 8 | 262144) if source == short else (0,):
            data = [work / f"{label}.raw" for label in ("original", "surface")]
            result = [subprocess.run([exe, source, dst, str(errors)], capture_output=True, check=True)
                      for exe, dst in zip(verify, data)]
            logs = [re.sub(rb" @ (?:0x)?[0-9a-fA-F]+\]", b" @ ctx]", r.stderr) for r in result]
            if logs[0] != logs[1] or result[0].stdout != result[1].stdout or not cmp(*data, shallow=False):
                raise ValueError(f"stock and candidate differ on {source.name}, err_recognition={errors}")
            trace = result[0].stdout.splitlines()
            bands = sum(row.startswith(b"band ") for row in trace)
            frames = sum(row.startswith(b"frame ") for row in trace)
            if source == intact and (data[0].read_bytes() != expected or not frames or not bands):
                raise ValueError("literal stream did not produce its independent PCM samples and callbacks")
            if source == short and b"Not enough data for an intra PCM block" not in logs[0]:
                raise ValueError(f"short PCM did not reach the macroblock error path: {logs[0]}")
            print(f"{source.name} errors={errors}: {frames} frames, {bands} bands, {data[0].stat().st_size} decoded bytes")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("streams", nargs="*", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        check(args.stock.resolve(), args.candidate.resolve(), [s.resolve() for s in args.streams], Path(tmp))
