"""Compare slice admission, discard decisions and frame/slice threading against stock."""
import argparse
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent)]

from cli_diagnostics import worker_messages
from header_check import compare

CONTEXT = re.compile(rb" @ (?:0x)?[0-9a-fA-F]+\]")


def decode(build, source, options, trace=False):
    args = [build / "ffmpeg", "-v", "debug" if trace else "error", *options]
    if trace:
        args.extend(["-debug", "pict"])
    result = subprocess.run([*args, "-i", source, "-map", "0:v", "-fps_mode", "passthrough",
                             "-f", "framemd5", "pipe:1"], capture_output=True)
    log = CONTEXT.sub(b"]", result.stderr)
    if trace:
        log = [line.split(b" slice:", 1)[1] for line in log.splitlines() if b" slice:" in line]
    else:
        # Frame discard can end the filter and encoder threads simultaneously.
        # Preserve the order and multiplicity of every diagnostic from each worker.
        log = worker_messages(log)
    return result.returncode, result.stdout, log


def check(stock, checked, clips):
    compare(stock, checked)
    options = [["-threads", "3", "-thread_type", kind] for kind in ("frame", "slice")]
    for what in ("-skip_frame", "-skip_loop_filter"):
        options.extend([["-threads", "1", what, level]
                        for level in ("none", "noref", "bidir", "nointra", "nokey", "all")])
    options.append(["-threads", "3", "-thread_type", "slice", "-flags2", "+fast"])
    frames = traces = 0
    for source in clips:
        for opts in options:
            expected = decode(stock, source, opts)
            actual = decode(checked, source, opts)
            if actual != expected:
                raise AssertionError((source, opts, expected[0], actual[0], expected[2], actual[2]))
            frames += sum(row[:1].isdigit() for row in expected[1].splitlines())
        opts = ["-threads", "1"]
        expected = decode(stock, source, opts, trace=True)
        actual = decode(checked, source, opts, trace=True)
        if actual != expected:
            raise AssertionError((source, "slice trace", expected[2][:2], actual[2][:2]))
        if not expected[2]:
            raise AssertionError((source, "stock produced no slice debug events"))
        traces += len(expected[2])
    print(f"{len(clips) * (len(options) + 1)} decode comparisons, {frames} frames and {traces} slice traces matched")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("stock", type=Path)
    cli.add_argument("checked", type=Path)
    cli.add_argument("clips", nargs="+", type=Path)
    args = cli.parse_args()
    check(args.stock.resolve(), args.checked.resolve(), [clip.resolve(strict=True) for clip in args.clips])
