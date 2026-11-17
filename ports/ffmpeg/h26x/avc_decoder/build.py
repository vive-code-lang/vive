"""Build the registered H.264 decoder's lifecycle, packet scheduling and frame output."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports, embed_exports
from bsf import annexb_build

GROUPS = {
    "aux": ("avc_reorder_count", "avc_draw_band", "avc_er_cache", "avc_er_macroblock", "avc_green_metadata"),
    "flush": ("avc_decoder_idr", "avc_decoder_seek", "avc_decoder_flush"),
    "lifecycle": ("avc_decoder_alloc_tables", "avc_decoder_free_tables", "avc_decoder_slice_context",
                  "avc_decoder_init", "avc_decoder_end", "avc_decoder_mb_maps", "avc_decoder_er_maps"),
    "nals": ("avc_nal_prefix", "avc_nal_last_needed", "avc_decode_nals"),
    "output": ("avc_finish_output", "avc_drain_output"),
    "packet": ("avc_decode_packet",),
}
FLAGS = ("--enable-parser=h264", "--enable-decoder=h264", "--enable-demuxer=h264,mov",
         "--enable-muxer=framecrc,framemd5,rawvideo")


def library(out, core, native, cc, cflags=(), local_exports=False):
    headers = out / "vive_avc_decoder"
    headers.mkdir(parents=True, exist_ok=True)
    public = "vive_avc_decoder.h"
    adapter = "avc_decoder_adapter.h"
    for name in (public, adapter):
        copyfile(HERE / name, headers / name)
        (out / name).write_text(f'#include "vive_avc_decoder/{name}"\n')
    copyfile(HERE.parent / "bit_context.h", headers / "bit_context.h")
    groups = []
    for family, roots in GROUPS.items():
        for suffix in ("_api.h", "_adapter.h"):
            copyfile(HERE / (family + suffix), headers / (family + suffix))
        source = HERE / (family + ".vive")
        grants = [source]
        if family == "aux":
            grants.append(core / "std/ambient_f32.vive")
        groups.append((source, roots, grants))
    if local_exports:
        embed_exports(out / adapter, native, core / "runtime", "VIVE_AVC_DECODER_LOCAL", public, groups)
    return archive_exports(out, native, core / "runtime", cc, public, "libvive_avc_decoder.a", groups, cflags)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, library, unit="h264dec", groups=GROUPS, version3=False)
