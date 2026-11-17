"""Compare filter-graph pads and a strided subtitle rectangle with the pinned FFmpeg build."""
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
    filename = f"src/fftools/{unit}.c"
    cmd = compile_command(stock, filename, f"fftools/{unit}.o")
    cmd[cmd.index(filename)] = str(source)
    cmd[1:1] = flags
    for option, target in [("-MF", obj.with_suffix(".d")), ("-MT", obj), ("-o", obj)]:
        cmd[cmd.index(option) + 1] = str(target)
    subprocess.run(cmd, cwd=stock, check=True)


def fixture(stock, candidate, work):
    original = (stock / "src").resolve()
    link = compile_command(stock, "libavformat/libavformat.a", "ffmpeg_g")
    includes = ["-I" + str(original / "fftools")]
    chosen = original
    if candidate:
        chosen = candidate / "source"
        includes[:0] = ["-I" + str(path) for path in (candidate / "link", candidate / "link/include", chosen)]
        # Match the command's checked fftools objects and archives. The probe
        # supplies its own main and compiles inside its selected filter TU.
        end = max(i for i, arg in enumerate(link) if arg.startswith("fftools/") and arg.endswith(".o")) + 1
        link[end:end] = [str(path) for path in sorted((candidate / "link").glob("*.a"))]
        for i, arg in enumerate(link):
            if arg not in ("fftools/ffmpeg.o", "fftools/ffmpeg_filter.o") and arg.startswith("fftools/") and arg.endswith(".o"):
                if (candidate / arg).exists():
                    link[i] = str(candidate / arg)

    entry = chosen / "fftools/ffmpeg.c"
    if not entry.exists():
        entry = original / "fftools/ffmpeg.c"
    prototype = work / "entry.h"
    prototype.write_text("int original_pad_probe_ffmpeg(int, char **);\n")
    renamed = work / "ffmpeg.o"
    compile_unit(stock, "ffmpeg", entry, renamed, [*includes, "-include", str(prototype),
                                                   "-Dmain=original_pad_probe_ffmpeg"])
    link[link.index("fftools/ffmpeg.o")] = str(renamed)
    tested = chosen / "fftools/ffmpeg_filter.c"
    obj = work / "ffmpeg_filter.o"
    compile_unit(stock, "ffmpeg_filter", HERE / "pad_fixture.c", obj,
                 [*includes, f'-DFILTER_SOURCE="{tested}"'])
    link[link.index("fftools/ffmpeg_filter.o")] = str(obj)
    exe = work / ("candidate" if candidate else "stock")
    link[link.index("-o") + 1] = str(exe)
    subprocess.run(link, cwd=stock, check=True)
    return exe


def compare(name, executables, args, work):
    outputs = []
    for exe in executables:
        run = subprocess.run([exe, *args], cwd=work, capture_output=True)
        if run.returncode:
            raise RuntimeError((name, exe, run.returncode, run.stderr.decode(errors="replace")))
        outputs.append(run.stdout)
    if not outputs[0] or outputs[0] != outputs[1]:
        raise ValueError(f"{name} output differs, {len(outputs[0])} stock bytes and {len(outputs[1])} candidate bytes")
    return {"case": name, "exit_code": 0, "compared_bytes": len(outputs[0])}


def check(stock, candidate, work):
    fixtures = [fixture(stock, build, work) for build in (None, candidate)]
    fixture_cases = ["audio-lists", "audio-selected-out-trim", "audio-channels-in-trim", "format-error",
                     "output-crop-rotate", "input-crop-rotate-output-scale", "output-vflip", "subtitle-rectangle"]
    rows = [compare(name, fixtures, [str(i)], work) for i, name in enumerate(fixture_cases)]
    (work / "input.raw").write_bytes(bytes((11 * i + 9 * (i // 73)) & 255 for i in range(16 * 12 * 3 * 9)))
    source = ["-nostdin", "-hide_banner", "-v", "error", "-f", "rawvideo", "-pixel_format", "rgb24",
              "-video_size", "16x12", "-framerate", "5"]
    sink = ["-threads", "1", "-c:v", "rawvideo", "-f", "rawvideo", "pipe:1"]
    programs = [stock / "ffmpeg", candidate / "ffmpeg"]
    rotations = [(f"rotation-{a}", ["-display_rotation", str(a)], []) for a in (90, 180, 270, 27)]
    for name, before, after in [
        *rotations,
        ("rotation-90-hflip", ["-display_rotation", "90", "-display_hflip"], []),
        ("rotation-270-vflip", ["-display_rotation", "270", "-display_vflip"], []),
        ("both-flips", ["-display_hflip", "-display_vflip"], []),
        ("zero-angle-vflip", ["-display_vflip"], []),
        ("no-autorotate", ["-display_rotation", "90", "-noautorotate"], []),
        ("out-scale-options", [], ["-s", "12x6", "-sws_flags", "neighbor"]),
        ("input-seek", ["-ss", "0.4"], []),
        ("output-trim", [], ["-ss", "0.4", "-t", "0.6"]),
    ]:
        rows.append(compare(name, programs, [*source, *before, "-i", "input.raw", *after, *sink], work))
    return rows


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock_build", type=Path)
    parser.add_argument("candidate_build", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        rows = check(args.stock_build.resolve(), args.candidate_build.resolve(), Path(tmp))
    print(json.dumps(rows, indent=2))
