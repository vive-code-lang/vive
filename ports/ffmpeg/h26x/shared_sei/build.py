"""Build the common H.264, HEVC and VVC SEI reader."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build

ROOTS = ("h2645_sei_dispatch", "sei_replace", "sei_reset", "sei_side_data", "sei_frame")
FLAGS = ("--enable-parser=h264,hevc,vvc", "--enable-decoder=h264,hevc,vvc",
         "--enable-demuxer=h264,hevc,vvc,mov,mpegts", "--enable-bsf=extract_extradata",
         "--enable-encoder=rawvideo", "--enable-muxer=framecrc,framemd5,rawvideo")


def library(out, native, cc, runtime, flags=()):
    headers = out / "shared_sei"
    headers.mkdir(parents=True, exist_ok=True)
    for name in ("vive_shared_sei.h", "shared_sei_adapter.h", "userdata_abi.h", "userdata_adapter.h",
                 "context_adapter.h", "output_adapter.h", "frame_abi.h", "frame_adapter.h"):
        copyfile(HERE / name, headers / name)
    copyfile(HERE.parent / "bit_context.h", headers / "h26x_bit_context.h")
    context = HERE / "context.vive"
    side = HERE / "side_data.vive"
    frame = HERE / "frame.vive"
    return archive_exports(out, native, runtime, cc, "shared_sei/vive_shared_sei.h", "libvive_shared_sei.a",
                           [(HERE / "dispatch.vive", ("h2645_sei_dispatch",), (HERE / "metadata.vive", HERE / "userdata.vive")),
                            (context, ("sei_replace", "sei_reset"), (context,)),
                            (side, ("sei_side_data",), (side,)),
                            (frame, ("sei_frame",), (frame, side))],
                           flags)


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, standalone, version3=False)
