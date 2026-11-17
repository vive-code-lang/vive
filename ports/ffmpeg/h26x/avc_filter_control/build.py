"""Build the H.264 slice executor and deblocking controls."""
from pathlib import Path
from bsf import annexb_build

HERE = Path(__file__).resolve().parent
GROUPS = {"parameters.vive": ("avc_filter_params", "avc_filter_policy"), "queue.vive": ("avc_slice_queue",)}
ROOTS = tuple(root for group in GROUPS.values() for root in group)
COMPONENTS = ("--enable-decoder=h264", "--enable-parser=h264", "--enable-demuxer=h264,mov",
              "--enable-muxer=framecrc,framemd5,rawvideo")


def build_library(out, core, native, cc, cflags=(), local_exports=False):
    return annexb_build.library(HERE, out, core, native, cc, cflags, local_exports, GROUPS,
                                "vive_avc_filter_control.h", "VIVE_AVC_FILTER_CONTROL_LOCAL",
                                extra_headers=(HERE / "avc_slice_queue_adapter.h", HERE.parent / "bit_context.h"))


def library(out, compiler, cc, runtime):
    return build_library(out, runtime.parent, compiler, cc)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, COMPONENTS, build_library, unit="h264_slice",
                            groups=GROUPS, version3=False)
