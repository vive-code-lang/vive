"""Build the common software AVC/HEVC video usability information reader."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build
from upstream.registration import checked_tables

ROOTS = ("h26x_vui",)
FLAGS = ("--enable-parser=h264,hevc", "--enable-decoder=h264,hevc",
         "--enable-demuxer=h264,hevc,mov", "--enable-muxer=framecrc,framemd5,rawvideo")


def library(out, native, cc, runtime, flags=()):
    out.mkdir(exist_ok=True, parents=True)
    for name in ("vive_h26x_vui.h", "vui_adapter.h"):
        copyfile(HERE / name, out / name)
    copyfile(HERE.parent / "bit_context.h", out / "h26x_bit_context.h")
    pairs = next(data for name, _, data in checked_tables(native, HERE.parent / "pixel_aspect.vive")
                 if name == "h26x_aspect_pairs")
    entries = ", ".join(f"{{ {pair >> 16}, {pair & 65535} }}" for pair in pairs)
    (out / "h26x_pixel_aspect_data.h").write_text(
        f"const AVRational ff_h2645_pixel_aspect[] = {{ {entries} }};\n")
    return archive_exports(out, native, runtime, cc, "vive_h26x_vui.h", "libvive_vui.a",
                           [(HERE / "metadata.vive", ROOTS, ())], flags)


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, standalone, version3=False)
