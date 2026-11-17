"""Build the registered AVC CAVLC inter macroblock predictor."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import NativeLibrary
from bsf import annexb_build

HERE = Path(__file__).resolve().parent
SOURCE = HERE / "inter.vive"
GEOMETRY = HERE.parent / "partition_cache.vive"
RECTS = {"cavlc_ref_rectangle": "avc_ref_rectangle", "cavlc_mv_rectangle": "avc_mv_rectangle"}
ROOTS = ("avc_cavlc_inter", *RECTS)
PROVIDER = NativeLibrary(HERE, "vive_avc_cavlc_inter.h", "avc_cavlc_inter_adapter.h",
                         "VIVE_AVC_CAVLC_INTER_LOCAL", "libvive_avc_cavlc_inter.a",
                         ((SOURCE, ("avc_cavlc_inter",), (SOURCE,)), (GEOMETRY, tuple(RECTS), ())),
                         procedures=RECTS)


def build_library(out, core, compiler, cc, flags=(), local=False):
    archive = PROVIDER.build(out, core, compiler, cc, local, flags=flags)
    copyfile(HERE.parent / "bit_context.h", out / "bit_context.h")
    return archive


def library(out, compiler, cc, runtime):
    return build_library(out, runtime.parent, compiler, cc)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    components = ("--enable-parser=h264", "--enable-decoder=h264", "--enable-demuxer=h264,mov",
                  "--enable-muxer=framecrc,framemd5,rawvideo")
    annexb_build.registered(args, HERE, components, build_library,
                            unit="h264_cavlc", groups={"prediction": ROOTS}, version3=False)
