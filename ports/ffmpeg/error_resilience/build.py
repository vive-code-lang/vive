"""Build the shared software decoder error-concealment engine in FFmpeg."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from avutil.local_exports import archive_exports, embed_exports
from bsf import annexb_build

GROUPS = {
    "state": ("er_init", "er_motion_geometry", "er_supported", "er_start", "er_add_slice",
              "er_propagate", "er_assign_types", "er_retire"),
    "pixels": ("er_put_dc_plane", "er_filter181", "er_guess_dc", "er_block_filter"),
    "motion": ("er_motion_score", "er_motion_guess", "er_motion_intra"),
    "frame": ("er_dc_average", "er_frame_end"),
}
FLAGS = ("--enable-decoder=h264,mpeg1video,mpeg2video,mpeg4,h263,msmpeg4v3,wmv2,wmv3,vc1,rv10,rv20",
         "--enable-parser=h264,mpegvideo,mpeg4video,h263,vc1",
         "--enable-demuxer=h264,mpegvideo,mpegps,mpegts,m4v,h263,avi,asf,vc1,vc1t,rm,mov",
         "--enable-bsf=extract_extradata",
         "--enable-muxer=framecrc,framemd5,rawvideo")


def library(out, core, native, cc, cflags=(), local_exports=False):
    directory = out / "vive_error_resilience"
    directory.mkdir(parents=True, exist_ok=True)
    public = "vive_error_resilience.h"
    adapter = "error_resilience_adapter.h"
    for name in (public, adapter):
        copyfile(HERE / name, directory / name)
        (out / name).write_text(f'#include "vive_error_resilience/{name}"\n')
    groups = []
    for family, roots in GROUPS.items():
        for suffix in ("_api.h", "_adapter.h"):
            copyfile(HERE / (family + suffix), directory / (family + suffix))
        source = HERE / (family + ".vive")
        groups.append((source, roots, (source,)))
    if local_exports:
        embed_exports(out / adapter, native, core / "runtime", "VIVE_ERROR_RESILIENCE_LOCAL", public, groups)
    return archive_exports(out, native, core / "runtime", cc, public, "libvive_error_resilience.a",
                           groups, cflags)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, library, unit="error_resilience",
                            groups=GROUPS, version3=False)
