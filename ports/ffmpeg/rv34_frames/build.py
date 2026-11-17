"""Build the registered RealVideo frame, slice and context drivers."""
from pathlib import Path
import shutil
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from avutil.local_exports import NativeLibrary
from bsf import annexb_build

ROOTS = {"frame.vive": ("rv34_frame",), "lifetime.vive": ("rv34_open", "rv34_close", "rv34_update"),
         "slice.vive": ("rv34_tail",), "packet.vive": ("rv34_history",)}
FLAGS = ("--enable-decoder=rv30,rv40", "--enable-parser=rv34",
         "--enable-demuxer=rm", "--enable-muxer=framecrc,framemd5,rawvideo")
GRANTS = tuple(HERE / file for file in ("state.vive", "lifetime.vive", "slice.vive", "frame.vive"))
PACKAGE = NativeLibrary(HERE, "rv34_frames.h", "rv34_frames_adapter.h", "VIVE_RV34_FRAMES_LOCAL",
                        "libvive_rv34_frames.a", tuple((HERE / file, roots, GRANTS) for file, roots in ROOTS.items()))


def library(out, core, native, cc, cflags=(), local_exports=False):
    out.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(HERE.parent / "bitstream/state.h", out / "vive_ff_bitstream_state.h")
    for header in HERE.glob("*_host.h"):
        shutil.copyfile(header, out / header.name)
    return PACKAGE.build(out, core, native, cc, local_exports, flags=cflags)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, library, unit="rv34", groups=ROOTS, version3=False)
