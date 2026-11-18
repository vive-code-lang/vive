"""Compare the registered prediction callbacks with the same pinned FFmpeg build."""
import argparse
from pathlib import Path
import shlex
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def compare(build, library, cc):
    source = (build / "src").resolve()
    cmd = [cc, "-O2", "-std=c17", "-DHAVE_AV_CONFIG_H", "-Dff_progress_frame_await=observe_progress",
           "-I", build, "-I", source,
           "-I", source / "libavcodec", "-I", source / "libavcodec/hevc", "-I", HERE]
    libs = [build / f"lib{name}/lib{name}.a" for name in ("avcodec", "avutil")]
    config = (build / "ffbuild/config.mak").read_text().splitlines()
    for name in ("avcodec", "avutil"):
        line = next(line for line in config if line.startswith(f"EXTRALIBS-{name}="))
        libs.extend(shlex.split(line.partition("=")[2]))
    with tempfile.TemporaryDirectory() as tmp:
        out = Path(tmp)
        entry = out / "checked.c"
        entry.write_text('#include "libavcodec/hevc/hevcdec.h"\n'
                         '#include "libavcodec/progressframe.h"\n#include <hevc_mvs_adapter.h>\n')
        rename = {"set_neighbour_available": "stock_neighbours", "luma_mv_merge_mode": "stock_merge",
                  "luma_mv_mvp_mode": "stock_predict"}
        subprocess.run([*cmd, *(f"-Dff_hevc_{name}={alias}" for name, alias in rename.items()),
                        "-c", source / "libavcodec/hevc/mvs.c", "-o", out / "stock.o"], check=True)
        subprocess.run([*cmd, HERE / "check_mvs.c", entry, out / "stock.o", library, *libs,
                        "-o", out / "compare"], check=True)
        subprocess.run([out / "compare"], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path, help="configured stock FFmpeg build directory")
    parser.add_argument("library", type=Path, help="checked libvive_hevc_mvs.a")
    parser.add_argument("--cc", default="cc")
    args = parser.parse_args()
    compare(args.stock.resolve(), args.library.resolve(), args.cc)
