"""Build the HEVC software decoder's reference picture manager."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build

DPB = ("hevc_ref_flags", "hevc_ref_mark", "hevc_ref_ctb", "hevc_ref_locate", "hevc_ref_clear",
       "hevc_ref_flush", "hevc_ref_neutral", "hevc_ref_output")
SLICE = ("hevc_slice_rpl",)
RPS = ("hevc_frame_rps", "hevc_frame_ref_count")
ALLOC = ("hevc_ref_new", "hevc_ref_missing")
FLAGS = ("--enable-parser=hevc", "--enable-decoder=hevc", "--enable-demuxer=hevc,mov,mpegts",
         "--enable-encoder=rawvideo", "--enable-muxer=framecrc,framemd5,rawvideo")


def library(out, native, cc, runtime, flags=()):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("vive_hevc_refs.h", "hevc_refs_adapter.h", "dpb_adapter.h", "slice_adapter.h", "rps_adapter.h",
                 "alloc_adapter.h", "planes_adapter.h"):
        copyfile(HERE / name, out / name)
    dpb, slice_rpl, rps, alloc, planes = (
        HERE / name for name in ("dpb.vive", "slice.vive", "rps.vive", "alloc.vive", "planes.vive"))
    groups = [(dpb, DPB, (dpb,)), (slice_rpl, SLICE, (slice_rpl,)), (rps, RPS, (rps,)),
              (alloc, ALLOC, (dpb, planes, alloc))]
    return archive_exports(out, native, runtime, cc, "vive_hevc_refs.h", "libvive_hevc_refs.a",
                           groups, flags)


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, standalone, version3=False)
