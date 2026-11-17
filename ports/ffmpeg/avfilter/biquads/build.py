"""Build the checked pass and band filter routines for FFmpeg."""
from pathlib import Path

from avfilter.registered_build import filter_library

HERE = Path(__file__).resolve().parent
FILTERS = "--enable-filter=lowpass,highpass,bandpass,bandreject,allpass,equalizer,biquad,bass,lowshelf,tiltshelf,treble,highshelf"
PCM = "pcm_s16le,pcm_s32le,pcm_f32le,pcm_f64le"
COMPONENTS = (FILTERS, "--enable-filter=aformat,asetnsamples,aresample,asendcmd",
              "--enable-demuxer=" + PCM, "--enable-decoder=" + PCM,
              "--enable-encoder=" + PCM, "--enable-muxer=" + PCM + ",framecrc")
ROOTS = {
    "channels.vive": ("biquad_channel", "biquad_plane_copy", "biquad_plane_zero", "biquad_plane_slide"),
    "configure.vive": ("biquad_configure",),
    "frames.vive": ("biquad_activate", "biquad_uninit"),
    "plane.vive": ("biquad_row_s16", "biquad_row_s32", "biquad_row_f32", "biquad_row_f64"),
    "reverse.vive": ("biquad_reverse",),
    "setup.vive": ("biquad_formats", "biquad_command"),
}

# These imported modules declare the ambient arithmetic and FFmpeg primitives
# used by each public entry. The other imports contain only checked operations.

def library(out, native, cc, runtime, flags=()):
    conversion = runtime.parent / "std/native/float_to_int.vive"
    dependencies = {
        "configure.vive": tuple(HERE / name for name in
                                ("width.vive", "setup.vive", "shelf.vive", "pass.vive", "transform.vive", "frames.vive")),
        "plane.vive": (HERE / "sections.vive", conversion),
    }
    groups = [(HERE / source, names, (HERE / source, *dependencies.get(source, ())))
              for source, names in ROOTS.items()]
    headers = ("biquads.h", "registered.h", "biquads_adapter.h", "biquads_frame_io.h",
               "config_io.h", "config_adapter.h")
    return filter_library(HERE, out, native, cc, runtime, groups, headers, flags,
                          asm_modules={HERE / "plane.vive": (conversion,)})


if __name__ == "__main__":
    from bsf import annexb_build

    def registered_library(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, COMPONENTS, registered_library, version3=False, programs=("ffmpeg",))
