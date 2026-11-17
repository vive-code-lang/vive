"""Compare the private decoder procedures in their real FFmpeg translation unit."""
import argparse
from collections import Counter
import json
import re
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from qualify import compile_command


def compile_object(stock, source, obj, flags=()):
    unit = "fftools/ffmpeg" if source.name == "ffmpeg.c" else "fftools/ffmpeg_dec"
    original = "src/" + unit + ".c"
    cc = compile_command(stock, original, unit + ".o")
    for option, path in [("-o", obj), ("-MT", obj), ("-MF", obj.with_suffix(".d"))]:
        cc[cc.index(option) + 1] = str(path)
    cc[cc.index(original)] = str(source)
    cc[1:1] = list(map(str, flags))
    subprocess.run(cc, cwd=stock, check=True)


def run(stock, candidate, work):
    upstream = (stock / "src").resolve()
    main = work / "original.o"
    prototype = work / "original.h"
    prototype.write_text("int decoder_original_main(int, char **);\n")
    compile_object(stock, upstream / "fftools/ffmpeg.c", main,
                   ["-include", prototype, "-Dmain=decoder_original_main"])
    records = []
    for name, source in [("stock", upstream), ("checked", candidate / "source")]:
        overlay = work / (name + ".c")
        overlay.write_text(f'#define DEC_SOURCE "{source}/fftools/ffmpeg_dec.c"\n'
                           f'#include "{HERE}/view_state.c"\n#include "{HERE}/state.c"\n')
        obj = work / (name + ".o")
        compile_object(stock, overlay, obj, ["-I" + str(candidate / "link"), "-I" + str(upstream / "fftools")])
        args = compile_command(stock, "libavformat/libavformat.a", "ffmpeg_g")
        args[args.index("fftools/ffmpeg.o")] = str(main)
        pos = args.index("fftools/ffmpeg_dec.o")
        args[pos] = str(obj)
        if name == "checked":
            args.insert(pos + 1, str(candidate / "link/libvive_ffmpeg_decode.a"))
        exe = work / name
        args[args.index("-o") + 1] = str(exe)
        subprocess.run(args, cwd=stock, check=True)
        cases = {}
        for group in ("frames", "views", "hardware"):
            run = subprocess.run([exe] if group == "frames" else [exe, group], capture_output=True)
            if run.returncode:
                raise ValueError((name, group, run.returncode, run.stdout, run.stderr))
            cases[group] = (run.stdout, re.sub(rb"0x[0-9a-fA-F]+", b"ADDR", run.stderr))
        records.append(cases)
    for group, (stdout, stderr) in records[0].items():
        actual, diagnostics = records[1][group]
        if stdout != actual:
            different = next(((a, b) for a, b in zip(stdout.splitlines(), actual.splitlines()) if a != b), None)
            raise ValueError((group, "decoder observations differ", different, len(stdout), len(actual)))
        if stderr != diagnostics:
            raise ValueError((group, "decoder diagnostics differ", stderr, diagnostics))
    cases = records[0]
    counts = dict(Counter(line.split(b" ", 1)[0].decode() for line in cases["frames"][0].splitlines()))
    for group in ("views", "hardware"):
        counts[group] = {"exit_code": 0, "observation_lines": len(cases[group][0].splitlines())}
    return counts


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock_build", type=Path)
    p.add_argument("candidate_build", type=Path)
    p.add_argument("--report", type=Path)
    args = p.parse_args()
    with tempfile.TemporaryDirectory(prefix="vive-decoder-state-") as temp:
        counts = run(args.stock_build.resolve(), args.candidate_build.resolve(), Path(temp))
    data = json.dumps(counts, indent=2)
    if args.report:
        args.report.write_text(data + "\n")
    print(data)
