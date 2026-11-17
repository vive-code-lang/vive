"""Compare FFmpeg descriptor, native resource and filename behavior in both DOS path profiles."""
import argparse
import collections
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
    with tempfile.TemporaryDirectory(prefix="ffmpeg-descriptors-") as temporary:
        work = Path(temporary)
        (work / "entry.h").write_text("int descriptor_command_main(int, char **);\n")
        compile_unit(stock, "ffmpeg", native / "ffmpeg.c", work / "main.o", ["-I" + str(native),
                     "-include", str(work / "entry.h"), "-Dmain=descriptor_command_main"])
        summaries = []
        for dos in (0, 1):
            comparison = []
            for mode in ("stock", "checked"):
                source = native / "ffmpeg_demux.c"
                includes = ["-I" + str(native)]
                link = compile_command(stock, "libavformat/libavformat.a", "ffmpeg_g")
                if mode == "checked":
                    source = checked / "source/fftools/ffmpeg_demux.c"
                    includes[:0] = ["-I" + str(checked / "link"), "-I" + str(checked / "source")]
                    for i, arg in enumerate(link):
                        if arg.startswith("fftools/") and arg.endswith(".o") and (checked / arg).exists():
                            link[i] = str(checked / arg)
                    end = max(i for i, arg in enumerate(link) if arg.endswith(".o")) + 1
                    link[end:end] = [str(a) for a in sorted((checked / "link").glob("libvive*.a"))]
                obj = work / "fixture.o"
                compile_unit(stock, "ffmpeg_demux", HERE / "descriptor_fixture.c", obj,
                             [*includes, f'-DTARGET_DEMUX_SOURCE="{source}"', f"-DDESCRIPTOR_DOS_PATHS={dos}"])
                for i, arg in enumerate(link):
                    if arg.endswith("fftools/ffmpeg.o"): link[i] = str(work / "main.o")
                    if arg.endswith("fftools/ffmpeg_demux.o"): link[i] = str(obj)
                exe = work / (mode + str(dos))
                link[link.index("-o") + 1] = str(exe)
                subprocess.run(link, cwd=stock, check=True)
                run = subprocess.run([exe], capture_output=True)
                if run.returncode:
                    raise RuntimeError((mode, dos, run.returncode, run.stderr.decode(errors="replace")))
                comparison.append(run.stdout)
            if not comparison[0] or comparison[0] != comparison[1]:
                a, b = [data.splitlines() for data in comparison]
                raise ValueError((dos, [(x, y) for x, y in zip(a, b) if x != y][:4]))
            counts = collections.Counter(line.split()[0].decode() for line in comparison[0].splitlines())
            summaries.append({"dos_paths": bool(dos), "stock_exit": 0, "checked_exit": 0,
                              "matched_bytes": len(comparison[0]), "rows": counts})
    return summaries


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock_build", type=Path)
    p.add_argument("checked_build", type=Path)
    a = p.parse_args()
    print(json.dumps(check(a.stock_build.resolve(), a.checked_build.resolve()), indent=2))
