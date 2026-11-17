"""Build the AAC decoder's checked channel layout, frame storage and configuration."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build

FLAGS = ("--enable-decoder=aac,aac_fixed,aac_latm,pcm_s16le,pcm_s32le,pcm_f32le",
         "--enable-encoder=aac,pcm_s16le,pcm_s32le,pcm_f32le", "--enable-parser=aac,aac_latm",
         "--enable-demuxer=aac,loas,mov,mpegts,wav,pcm_s16le,pcm_f32le",
         "--enable-muxer=adts,latm,mov,mp4,ipod,framecrc,framemd5,null,wav,pcm_s16le,pcm_s32le,pcm_f32le",
         "--enable-protocol=md5", "--enable-filter=aformat,aresample,anull,sine", "--enable-indev=lavfi")
MODULES = {
    "order": ("aac_layout_count", "aac_layout_order"),
    "mapping": ("aac_layout_default", "aac_layout_find"),
    "storage": ("aac_layout_frame", "aac_layout_output", "aac_layout_trial"),
    "asc": ("aac_layout_asc", "aac_layout_asc_buffer", "aac_layout_ga", "aac_layout_eld"),
    "lifecycle": ("aac_layout_init", "aac_layout_flush", "aac_layout_close"),
}
ROOTS = tuple(name for roots in MODULES.values() for name in roots)


def library(out, native, cc, runtime, flags=()):
    out.mkdir(exist_ok=True, parents=True)
    copyfile(HERE / "vive_aac_layout.h", out / "vive_aac_layout.h")
    for header in HERE.glob("*_adapter.h"):
        copyfile(header, out / ("vive_aac_layout_" + header.name))
    groups = []
    for module, roots in MODULES.items():
        source = HERE / (module + ".vive")
        groups.append((source, roots, () if module == "order" else (source,)))
    return archive_exports(out, native, runtime, cc, "vive_aac_layout.h", "libvive_aac_layout.a", groups, flags)


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    (args.out / args.mode / "fftools/resources").mkdir(parents=True, exist_ok=True)
    annexb_build.registered(args, HERE, FLAGS, standalone, feature="aac-layout")
