"""Compare option ownership, help classes, hardware aliases and CPU-limit behavior in four platform profiles."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from qualify import compile_command


def compile_unit(stock, unit, source, obj, flags):
    original = "src/fftools/" + unit + ".c"
    cmd = compile_command(stock, original, "fftools/" + unit + ".o")
    cmd[cmd.index(original)] = str(source)
    cmd[1:1] = flags
    for key, value in [("-o", obj), ("-MT", obj), ("-MF", obj.with_suffix(".d"))]:
        cmd[cmd.index(key) + 1] = str(value)
    subprocess.run(cmd, cwd=stock, check=True)


def check(stock, checked):
    native = (stock / "src/fftools").resolve()
    with tempfile.TemporaryDirectory(prefix="ffmpeg-option-context-") as temporary:
        work = Path(temporary)
        (work / "entry.h").write_text("int context_command_main(int, char **);\n")
        compile_unit(stock, "ffmpeg", native / "ffmpeg.c", work / "main.o", ["-I" + str(native),
                     "-include", str(work / "entry.h"), "-Dmain=context_command_main"])
        summaries = []
        for profile in range(4):
            comparison = []
            for mode in ("stock", "checked"):
                source = native / "ffmpeg_opt.c"
                includes = ["-I" + str(native)]
                link = compile_command(stock, "libavformat/libavformat.a", "ffmpeg_g")
                if mode == "checked":
                    source = checked / "source/fftools/ffmpeg_opt.c"
                    includes[:0] = ["-I" + str(checked / "link"), "-I" + str(checked / "source")]
                    for i, arg in enumerate(link):
                        if arg.startswith("fftools/") and arg.endswith(".o") and (checked / arg).exists():
                            link[i] = str(checked / arg)
                    end = max(i for i, arg in enumerate(link) if arg.endswith(".o")) + 1
                    link[end:end] = [str(a) for a in sorted((checked / "link").glob("libvive*.a"))]
                obj = work / "fixture.o"
                compile_unit(stock, "ffmpeg_opt", HERE / "context_fixture.c", obj,
                             [*includes, f'-DTARGET_OPTION_SOURCE="{source}"', f"-DOPTION_TEST_PROFILE={profile}"])
                for i, arg in enumerate(link):
                    if arg.endswith("fftools/ffmpeg.o"): link[i] = str(work / "main.o")
                    if arg.endswith("fftools/ffmpeg_opt.o"): link[i] = str(obj)
                exe = work / (mode + str(profile))
                link[link.index("-o") + 1] = str(exe)
                subprocess.run(link, cwd=stock, check=True)
                run = subprocess.run([exe], capture_output=True)
                if run.returncode:
                    raise RuntimeError((mode, profile, run.returncode, run.stderr.decode(errors="replace")))
                comparison.append((run.stdout, run.stderr))
            if not comparison[0][0] or comparison[0] != comparison[1]:
                raise ValueError((profile, [(len(out), err[-240:]) for out, err in comparison]))
            out, err = comparison[0]
            lines = [line.decode() for line in out.splitlines() if line.startswith(
                (b"cleanup ", b"devices ", b"help ", b"timelimit "))]
            summaries.append({"profile": profile, "stock_exit": 0, "checked_exit": 0,
                              "stdout_bytes": len(out), "stderr_bytes": len(err), "observations": lines})
    return summaries


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock_build", type=Path)
    p.add_argument("checked_build", type=Path)
    a = p.parse_args()
    print(json.dumps(check(a.stock_build.resolve(), a.checked_build.resolve()), indent=2))
