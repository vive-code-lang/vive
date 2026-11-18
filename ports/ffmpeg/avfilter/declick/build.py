"""Build the registered FFmpeg impulse and clipping restoration filters."""
from pathlib import Path

from avfilter.registered_build import filter_library
from bsf import annexb_build

HERE = Path(__file__).resolve().parent
FILTERS = "--enable-filter=adeclick,adeclip"
GROUPS = {
    "window": ("dc_geometry", "dc_window"),
    "solver": ("dc_predict", "dc_factor", "dc_substitute"),
    "samples": ("dc_clicks", "dc_clips", "dc_apply", "dc_overlap", "dc_repairs", "dc_enabled"),
    "frame": ("dc_prepare", "dc_finish", "dc_activate", "dc_summary"),
}
ROOTS = tuple(root for group in GROUPS.values() for root in group)
PCM = "pcm_f64le,pcm_s16le"
OPTIONS = (FILTERS, "--enable-filter=asetnsamples,asetpts,asettb,asplit,anull,anullsink,aresample,aformat",
           "--enable-demuxer=" + PCM + ",flac", "--enable-decoder=" + PCM + ",flac", "--enable-encoder=" + PCM,
           "--enable-muxer=" + PCM + ",framecrc,null")


def build_library(out, core, native, cc, flags, local):
    sources = [HERE / (name + ".vive") for name in GROUPS]
    arithmetic = core / "std/ambient_f64.vive"
    groups = [(source, GROUPS[source.stem], (*sources, arithmetic)) for source in sources]
    return filter_library(HERE, out, native, cc, core / "runtime", groups,
                          ("declick.h", "adapter.h", "declick_config.h", "declick_channel.h"),
                          flags)


def library(out, native, cc, runtime):
    return build_library(out, runtime.parent, native, cc, (), False)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, OPTIONS, build_library, version3=False, programs=("ffmpeg",))
