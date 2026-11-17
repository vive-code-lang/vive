"""Build FFmpeg's registered channel routing filters with checked Surface workers."""
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports
from bsf import annexb_build

HERE = Path(__file__).resolve().parent
ROOTS = {
    "map": ("channelmap_mode", "channelmap_init", "channelmap_config", "channelmap_frame", "channelmap_formats"),
    "split": ("channelsplit_init", "channelsplit_formats", "channelsplit_activate", "channelsplit_uninit"),
    "join": ("join_init", "join_config", "join_formats", "join_activate", "join_uninit"),
    "merge": ("amerge_routes", "amerge_samples", "amerge_query", "amerge_activate", "amerge_init",
              "amerge_config"),
}
FILTERS = "--enable-filter=channelmap,channelsplit,join,amerge"
PCM = "pcm_s16le,pcm_s32le,pcm_f32le,pcm_f64le,pcm_u8"
COMPONENTS = (FILTERS, "--enable-filter=aformat,asetnsamples,asplit,aresample,atrim,asetpts",
              "--enable-demuxer=" + PCM + ",wav", "--enable-decoder=" + PCM,
              "--enable-encoder=" + PCM, "--enable-muxer=" + PCM + ",framecrc,wav")


def build_library(out, core, native, cc, flags, local):
    include = out / "channel_routing"
    include.mkdir(exist_ok=True, parents=True)
    for header in HERE.glob("*.h"):
        shutil.copyfile(header, include / header.name)
    groups = [(HERE / f"{module}.vive", roots, (HERE / f"{module}.vive",))
              for module, roots in ROOTS.items()]
    return archive_exports(out, native, core / "runtime", cc, "channel_routing/routing.h",
                           "libvive_channel_routing.a", groups, flags)


def library(out, native, cc, runtime):
    return build_library(out, runtime.parent, native, cc, (), False)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, COMPONENTS, build_library, version3=False,
                            programs=("ffmpeg",))
