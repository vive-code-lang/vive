"""Build AVC sequence and picture parameter sets into libavcodec."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build

GROUPS = {"sps.vive": ("avc_ps_sps",), "pps.vive": ("avc_ps_pps", "avc_ps_clear"),
          "matrices.vive": ("avc_ps_matrices", "avc_ps_dequant", "avc_ps_chroma_qp")}
FLAGS = ("--enable-parser=h264", "--enable-decoder=h264", "--enable-demuxer=h264,mov,mpegts",
         "--enable-encoder=rawvideo", "--enable-muxer=framecrc,framemd5,rawvideo")


def library(out, native, cc, runtime, flags=()):
    out.mkdir(parents=True, exist_ok=True)
    for header in (HERE / "vive_avc_ps.h", HERE / "avc_ps_sps.h", HERE / "avc_ps_adapter.h",
                   HERE / "avc_ps_sps_adapter.h", HERE / "avc_ps_pps_adapter.h", HERE.parent / "bit_context.h"):
        copyfile(header, out / header.name)
    groups = [(HERE / name, roots, (HERE / name,)) for name, roots in GROUPS.items()]
    return archive_exports(out, native, runtime, cc, "vive_avc_ps.h", "libvive_avc_ps.a", groups, flags)


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)
    opts = annexb_build.options(HERE, __doc__)
    annexb_build.registered(opts, HERE, FLAGS, standalone, unit="h264_ps", groups=GROUPS, version3=False)
