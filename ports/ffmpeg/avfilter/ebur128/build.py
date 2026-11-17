"""Build FFmpeg's registered EBU R128 audio scanner and video meter."""
from pathlib import Path

from avfilter.registered_build import filter_library
from bsf import annexb_build

HERE = Path(__file__).resolve().parent
GROUPS = {
    "coefficients": ("ebu_coefficients",),
    "config": ("ebu_init", "ebu_input", "ebu_output", "ebu_finish", "ebu_formats"),
    "dsp": ("ebu_pass", "ebu_peak", "ebu_merge_peaks", "ebu_db"),
    "frame": ("ebu_activate",),
    "integration": ("ebu_histograms", "ebu_tick"),
    "report": ("ebu_report_tick", "ebu_report_summary"),
    "video": ("ebu_video_config", "ebu_video_background", "ebu_video_render"),
}
ROOTS = tuple(root for roots in GROUPS.values() for root in roots)
FILTERS = "--enable-filter=ebur128"
OPTIONS = (FILTERS, "--enable-filter=aformat,aresample,asetnsamples,asetpts,asettb,ametadata,anull,anullsink,nullsink",
           "--enable-demuxer=pcm_f64le,pcm_s16le", "--enable-decoder=pcm_f64le,pcm_s16le",
           "--enable-encoder=pcm_f64le,pcm_s16le,rawvideo", "--enable-muxer=pcm_f64le,pcm_s16le,rawvideo,framecrc,null")


def build_library(out, core, native, cc, flags, local):
    floats = (core / "std/ambient_f32.vive", core / "std/ambient_f64.vive")
    native_int = core / "std/native/float_to_int.vive"
    groups = []
    for name, roots in GROUPS.items():
        source = HERE / (name + ".vive")
        helpers = (native_int,) if name == "integration" else (HERE / "dsp.vive", HERE / "channels.vive")
        groups.append((source, roots, tuple(dict.fromkeys((source, *helpers, *floats)))))
    return filter_library(HERE, out, native, cc, core / "runtime", groups,
                          ("ebur128.h", "adapter.h", "audio_adapter.h", "video_adapter.h", "report_adapter.h"),
                          ("-fno-fast-math", "-fno-math-errno", "-fno-signed-zeros", *flags),
                          asm_modules={HERE / "integration.vive": (native_int,)})


def library(out, native, cc, runtime):
    return build_library(out, runtime.parent, native, cc, (), False)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, OPTIONS, build_library, version3=False, programs=("ffmpeg",))
