"""Build the checked HEVC sequence parameter set reader for pinned FFmpeg."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports, embed_exports
from bsf import annexb_build

VUI = ("hevc_vui",)
SETS = ("hevc_forget_vps", "hevc_decode_sequence", "hevc_uninit_sets")
SYNTAX = ("hevc_parse_sps",)
EQUAL = ("hevc_sps_same_data",)
ROOTS = VUI + SETS + SYNTAX + EQUAL
FLAGS = ("--enable-parser=hevc", "--enable-decoder=hevc", "--enable-demuxer=hevc,mov,mpegts",
         "--enable-encoder=rawvideo", "--enable-muxer=framecrc,framemd5,rawvideo")


def library(out, native, cc, runtime, flags=(), local=False):
    out.mkdir(parents=True, exist_ok=True)
    copyfile(HERE.parent / "bit_context.h", out / "h26x_bit_context.h")
    for header in ("vive_hevc_sps.h", "hevc_sps_vui_adapter.h", "sets_adapter.h", "nal_adapter.h", "sps_adapter.h", "sps_members.h", "sps_fields.inc"):
        copyfile(HERE / header, out / header)
    groups = [(HERE / name, roots, (HERE / name,)) for name, roots in
              (("vui.vive", VUI), ("sets.vive", SETS), ("sps.vive", SYNTAX))]
    groups.append((runtime.parent / "std/byte_order.vive", EQUAL, ()))
    procedures = {EQUAL[0]: "byte_equal"}
    if local:
        embed_exports(out / "sets_adapter.h", native, runtime, "VIVE_HEVC_SPS_LOCAL",
                      "vive_hevc_sps.h", groups, procedures=procedures)
    return archive_exports(out, native, runtime, cc, "vive_hevc_sps.h", "libvive_hevc_sps.a",
                           groups, flags, procedures=procedures)


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags, local)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, standalone, version3=False)
