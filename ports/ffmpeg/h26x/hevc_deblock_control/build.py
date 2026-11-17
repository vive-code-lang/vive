"""Build the Surface HEVC deblocking controller inside the software decoder."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build

ROOTS = {"thresholds.vive": "hevc_predict_qp", "ctb.vive": "hevc_deblock_ctb",
         "strength.vive": "hevc_boundary_strengths"}
FLAGS = ("--enable-decoder=hevc", "--enable-parser=hevc", "--enable-demuxer=hevc,mov,matroska,mpegts",
         "--enable-encoder=rawvideo", "--enable-muxer=framecrc,framemd5,rawvideo")


def library(out, native, cc, runtime, flags=()):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("hevc_deblock_control.h", "hevc_deblock_control_adapter.h"):
        copyfile(HERE / name, out / name)
    copyfile(HERE / "strength_adapter.h", out / "hevc_deblock_strength_adapter.h")
    groups = [(HERE / source, (root,), () if source == "thresholds.vive" else (HERE / source,))
              for source, root in ROOTS.items()]
    return archive_exports(out, native, runtime, cc, "hevc_deblock_control.h",
                           "libvive_hevc_deblock_control.a", groups, flags)


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, standalone, unit="hevc/filter",
                            groups={name: (root,) for name, root in ROOTS.items()}, version3=False)
