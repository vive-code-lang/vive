"""Build the H.264 deblocking and weighted prediction DSP callbacks."""
from pathlib import Path

from bsf import annexb_build

HERE = Path(__file__).resolve().parent
GROUPS = {"edge.vive": ("avc_deblock_edge",),
          "edge_words.vive": ("avc_deblock_words",),
          "weight.vive": ("avc_weight_block", "avc_biweight_block")}
ROOTS = (*GROUPS["edge.vive"], *GROUPS["weight.vive"])
WORD_CONFIGS = (("ARCH_AARCH64", "HAVE_NEON"), ("ARCH_X86", "HAVE_X86ASM", "HAVE_SSE2_EXTERNAL"),
                ("ARCH_X86", "HAVE_X86ASM", "HAVE_AVX_EXTERNAL"))
WORD_ROOTS = tuple((flags, "avc_deblock_words") for flags in WORD_CONFIGS)
FLAGS = ("--enable-parser=h264", "--enable-decoder=h264", "--enable-demuxer=h264,mov",
         "--enable-muxer=rawvideo,framecrc,framemd5")


def build_library(out, core, native, cc, flags=(), local_exports=False):
    return annexb_build.library(HERE, out, core, native, cc, flags, local_exports, GROUPS,
                                "vive_avc_pixel_dsp.h", "VIVE_AVC_PIXEL_DSP_LOCAL",
                                extra_headers=(HERE.parents[1] / "avutil/overlap_view.h", HERE / "avc_dsp_dispatch.h"))


def library(out, compiler, cc, runtime):
    return build_library(out, runtime.parent, compiler, cc)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, build_library, version3=False)
    if args.mode == "vive":
        target = args.out.resolve() / args.mode
        config = set((target / "config.h").read_text().splitlines())
        groups = {"portable": ROOTS}
        if any(all(f"#define {flag} 1" in config for flag in flags) for flags in WORD_CONFIGS):
            groups["words"] = GROUPS["edge_words.vive"]
        annexb_build.check_registered_exports(target, "h264dsp", groups, args.local_exports)
