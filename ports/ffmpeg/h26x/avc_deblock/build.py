"""Build H.264's checked macroblock scheduling and deblocking thresholds."""
from pathlib import Path
from bsf import annexb_build

HERE = Path(__file__).resolve().parent
GROUPS = {"thresholds.vive": ("avc_edge_thresholds",), "macroblock.vive": ("avc_deblock_mb",)}
ROOTS = tuple(root for group in GROUPS.values() for root in group)
COMPONENTS = ("--enable-decoder=h264", "--enable-parser=h264", "--enable-demuxer=h264,mov",
              "--enable-muxer=framecrc,framemd5,rawvideo")


def build_library(out, core, native, cc, cflags=(), local_exports=False):
    return annexb_build.library(HERE, out, core, native, cc, cflags, local_exports, GROUPS,
                                "vive_avc_deblock.h", "VIVE_AVC_DEBLOCK_LOCAL",
                                extra_headers=(HERE / "avc_deblock_mb.h",))


def library(out, compiler, cc, runtime):
    return build_library(out, runtime.parent, compiler, cc)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, COMPONENTS, build_library, unit="h264_loopfilter",
                            groups=GROUPS, version3=False)
