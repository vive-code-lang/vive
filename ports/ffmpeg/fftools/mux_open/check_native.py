"""Compare native streamcopy parameter state, side-data ownership, and forced chapter times."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from qualify import compile_command


def compile_unit(stock, unit, src, dst, flags):
    original = "src/fftools/" + unit + ".c"
    cmd = compile_command(stock, original, "fftools/" + unit + ".o")
    cmd[cmd.index(original)] = str(src)
    cmd[1:1] = flags
    for key, value in [("-o", dst), ("-MT", dst), ("-MF", dst.with_suffix(".d"))]:
        cmd[cmd.index(key) + 1] = str(value)
    subprocess.run(cmd, cwd=stock, check=True)


def check(stock, checked):
    upstream = (stock / "src/fftools").resolve()
    with tempfile.TemporaryDirectory(prefix="mux-parameters-") as tmp:
        work = Path(tmp)
        (work / "entry.h").write_text("int original_command_main(int, char **);\n")
        compile_unit(stock, "ffmpeg", upstream / "ffmpeg.c", work / "main.o",
                     ["-I" + str(upstream), "-include", str(work / "entry.h"), "-Dmain=original_command_main"])
        results = []
        for mode in ("stock", "checked"):
            source = upstream / "ffmpeg_mux_init.c"
            inc = ["-I" + str(upstream)]
            link = compile_command(stock, "libavformat/libavformat.a", "ffmpeg_g")
            if mode == "checked":
                source = checked / "source/fftools/ffmpeg_mux_init.c"
                inc[:0] = ["-I" + str(checked / "source"), "-I" + str(checked / "link")]
                # Replace shared command objects as in the qualified command, keeping
                # the fixture's includes and all already registered sibling packages.
                for i, v in enumerate(link):
                    obj = checked / v
                    if v.startswith("fftools/") and v.endswith(".o") and obj.exists():
                        link[i] = str(obj)
                last = max(i for i, a in enumerate(link) if a.endswith(".o")) + 1
                link[last:last] = [str(a) for a in sorted((checked / "link").glob("libvive*.a"))]
            compile_unit(stock, "ffmpeg_mux_init", HERE / "parameter_fixture.c", work / "fixture.o",
                         [*inc, f'-DMUX_INIT_SOURCE="{source}"'])
            for i, obj in enumerate(link):
                if obj.endswith("fftools/ffmpeg_mux_init.o"):
                    link[i] = str(work / "fixture.o")
                elif obj.endswith("fftools/ffmpeg.o"):
                    link[i] = str(work / "main.o")
            exe = work / mode
            link[link.index("-o") + 1] = str(exe)
            subprocess.run(link, cwd=stock, check=True)
            run = subprocess.run([exe], capture_output=True)
            if run.returncode or run.stderr:
                raise RuntimeError((mode, run.returncode, run.stderr.decode(errors="replace")))
            results.append(run.stdout)
        assert results[0] == results[1]
        rows = results[0].splitlines()
        return {"chapter_timestamps": [int(row.split()[-1]) for row in rows if row.startswith(b"keyframe ")],
                "streamcopy_cases": sum(not row.startswith(b"keyframe ") for row in rows),
                "matched_bytes": len(results[0])}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock_build", type=Path)
    p.add_argument("candidate_build", type=Path)
    a = p.parse_args()
    print(json.dumps(check(a.stock_build.resolve(), a.candidate_build.resolve()), indent=2))
