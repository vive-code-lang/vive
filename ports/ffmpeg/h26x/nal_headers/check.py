"""Compare registered decoder output and every 16-bit NAL header with FFmpeg 8.1.1."""
import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path.insert(0, str(PORT / "upstream"))
sys.path.insert(0, str(PORT))
from h264_nal_check import pcm_fixture
from qoi_upstream_check import link_line


def check(build, library, clips, cc):
    stock = (build / "src").resolve()
    env = os.environ | {"GIT_CEILING_DIRECTORIES": str(build.parent)}
    with tempfile.TemporaryDirectory() as temp:
        tmp = Path(temp)
        relative = Path("libavcodec/h2645_parse.c")
        checked = tmp / relative
        checked.parent.mkdir()
        checked.write_bytes((stock / relative).read_bytes())
        subprocess.run(["git", "apply", "--include=" + str(relative), HERE / "ffmpeg.patch"],
                       cwd=tmp, env=env | {"GIT_CEILING_DIRECTORIES": str(tmp.parent)}, check=True)
        common = [cc, "-std=c11", "-O2", "-I", build, "-I", stock, "-I", stock / "libavcodec",
                  "-I", HERE, "-I", library.parent]
        observations = []
        traces = []
        for candidate in (False, True):
            command = ([*common[:1], "-DCONFIG_LIBVIVE_NAL_HEADERS=1", "-I", tmp, *common[1:]]
                       if candidate else common)
            probe = tmp / ("checked-probe" if candidate else "stock-probe")
            subprocess.run([*command, HERE / "probe.c", *([library] if candidate else []),
                            build / "libavutil/libavutil.a", "-lm", "-lpthread", "-o", probe],
                           check=True)
            observations.append(subprocess.check_output([probe]))
            traces.append(subprocess.check_output([probe, "names"]))
        if traces[0] != traces[1] or len(traces[1].splitlines()) != 160:
            raise ValueError("AVC, HEVC, VVC or LCEVC debug labels differ from the registered readers")
        print("160 complete decoder log messages match", flush=True)
        if observations[0] != observations[1]:
            first = next(i for i, (a, b) in enumerate(zip(*observations)) if a != b)
            index = first // 24
            raise ValueError(f"header 0x{index % 65536:04x}, codec {index // 131072}, "
                             f"{8 + index // 65536 % 2 * 8} active bits, field {first % 24 // 4}")
        if len(observations[0]) != 4 * 2 * 65536 * 24:
            raise ValueError("incomplete header probe")
        unit = tmp / "h2645_parse.o"
        subprocess.run([*common, "-DCONFIG_LIBVIVE_NAL_HEADERS=1", "-c", checked, "-o", unit],
                       check=True)
        undefined = subprocess.check_output(["nm", "-u", unit], text=True)
        if "vive_h26x_header" not in undefined:
            raise ValueError("registered packet splitter did not import the Surface reader")
        exe = tmp / "ffmpeg"
        args = link_line(build)
        args[args.index("-o") + 1] = exe
        args.insert(1, unit)
        args.append(library)
        subprocess.run(args, cwd=build, check=True)
        fixture = tmp / "ipcm.h264"
        fixture.write_bytes(pcm_fixture()[0])
        for clip in [fixture, *clips]:
            args = ["-v", "error", "-xerror", "-threads", "1", "-i", clip, "-map", "0:v:0",
                    "-an", "-fps_mode", "passthrough", "-f", "framecrc", "-"]
            a, b = [subprocess.check_output([program, *args]) for program in (build / "ffmpeg", exe)]
            frames = sum(line.startswith(b"0,") for line in a.splitlines())
            if a != b or not frames:
                raise ValueError(f"decoder output differs for {clip}")
            print(f"{clip.name}: {frames} frames match")
    print("524288 direct header observations match")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock_build", type=Path)
    parser.add_argument("library", type=Path)
    parser.add_argument("clips", nargs="*", type=Path)
    parser.add_argument("--cc", default=os.environ.get("CC", "cc"))
    args = parser.parse_args()
    check(args.stock_build.resolve(), args.library.resolve(), [p.resolve() for p in args.clips], args.cc)
