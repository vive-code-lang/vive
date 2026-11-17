"""Build the Surface Dolby Vision RPU encoder in its registered FFmpeg consumers."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build

FLAGS = ("--enable-bsf=dovi_rpu,hevc_mp4toannexb",
         "--enable-decoder=av1,hevc", "--enable-parser=av1,hevc",
         "--enable-demuxer=hevc,mov,ivf,obu", "--enable-muxer=hevc,ivf,obu,framecrc,framemd5")
MODULES = {
    "configure": ("dovi_encode_level", "dovi_encode_configure"),
    "generate": ("dovi_encode_generate",),
    "mapping": ("dovi_encode_mapping", "dovi_encode_mapping_budget"),
    "extensions": ("dovi_encode_extension",),
    "rational": ("dovi_encode_q2den",),
    "color": ("dovi_encode_color",),
    "wrap": ("dovi_encode_wrap", "dovi_encode_escape"),
}
ROOTS = tuple(name for roots in MODULES.values() for name in roots if name != "dovi_encode_level")


def library(out, native, cc, runtime, flags=()):
    out.mkdir(exist_ok=True, parents=True)
    copyfile(HERE / "vive_dovi_encoder.h", out / "vive_dovi_encoder.h")
    copyfile(HERE / "adapter.h", out / "vive_dovi_encoder_adapter.h")
    for h in HERE.glob("*_adapter.h"):
        copyfile(h, out / ("vive_dovi_encoder_" + h.name))
    groups = []
    for module, roots in MODULES.items():
        src = HERE / (module + ".vive")
        grants = (src,) if module == "configure" else (src, HERE / "bits.vive")
        groups.append((src, roots, grants))
    return archive_exports(out, native, runtime, cc, "vive_dovi_encoder.h",
                           "libvive_dovi_encoder.a", groups, flags)


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    (args.out / args.mode / "fftools/resources").mkdir(parents=True, exist_ok=True)
    annexb_build.registered(args, HERE, FLAGS, standalone, version3=False)
