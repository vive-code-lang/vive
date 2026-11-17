"""Build FFmpeg's checked motion estimation and decoder comparison functions."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from avutil.local_exports import archive_exports, embed_exports
from bsf import annexb_build

GROUPS = {
    "metrics": ("me_zero", "me_metric_select", "me_metric_tiles", "me_coeff_abs", "me_hadamard"),
    "pixels": ("me_sad", "me_sse", "me_median_sad", "me_nsse", "me_vertical"),
    "encoder": ("me_encoder_score", "me_coefficient_bits"),
}
GPL = "me_encoder_dct264"
FLAGS = ("--enable-encoder=mpeg1video,mpeg2video,mpeg4", "--enable-decoder=mpeg1video,mpeg2video,mpeg4,h264,rawvideo",
         "--enable-parser=mpegvideo,mpeg4video,h264", "--enable-demuxer=rawvideo,mpegvideo,m4v,h264,mov",
         "--enable-muxer=mpeg1video,mpeg2video,m4v,framecrc")


def library(out, core, native, cc, cflags=(), local_exports=False):
    directory = out / "vive_me_cmp"
    directory.mkdir(parents=True, exist_ok=True)
    for path in HERE.glob("*.h"):
        copyfile(path, directory / path.name)
    public = "vive_me_cmp.h"
    (out / public).write_text(f'#include "vive_me_cmp/{public}"\n')
    include = '#include "vive_me_cmp/me_cmp_adapter.h"\n'
    adapter = out / "me_cmp_adapter.h"
    adapter.write_text(include)
    base = [(HERE / (f + ".vive"), names, (HERE / (f + ".vive"),)) for f, names in GROUPS.items()]
    gpl = [(HERE / "encoder_gpl.vive", (GPL,), (HERE / "encoder_gpl.vive",))]
    if local_exports:
        # FFmpeg's license choice also controls the bodies compiled into the caller.
        for name, groups in (("me_cmp_lgpl.h", base), ("me_cmp_gpl.h", [*base, *gpl])):
            entry = out / name
            entry.write_text(include)
            embed_exports(entry, native, core / "runtime", "VIVE_ME_CMP_LOCAL", public, groups)
        adapter.write_text('#if CONFIG_GPL\n#include "me_cmp_gpl.h"\n#else\n#include "me_cmp_lgpl.h"\n#endif\n')
    archive_exports(out, native, core / "runtime", cc, public, "libvive_me_cmp_gpl.a", gpl, cflags)
    return archive_exports(out, native, core / "runtime", cc, public, "libvive_me_cmp.a", base, cflags)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, library, unit="me_cmp", groups=GROUPS, version3=False)
