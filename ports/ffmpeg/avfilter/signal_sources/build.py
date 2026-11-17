"""Build FFmpeg's registered sine, silence and colored-noise audio sources."""
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports
from bsf import annexb_build

HERE = Path(__file__).resolve().parent
ROOTS = {
    "source.vive": ("source_duration", "source_activate", "source_formats"),
    "sine.vive": ("source_sine_table", "source_sine_phase", "source_sine_row"),
    "noise.vive": tuple("source_noise_" + kind for kind in
                        ("seed", "white", "pink", "brown", "blue", "violet", "velvet")),
}
FILTERS = "--enable-filter=sine,anullsrc,anoisesrc"
COMPONENTS = (FILTERS, "--enable-indev=lavfi", "--enable-filter=aformat,aresample",
              "--enable-encoder=pcm_s16le,pcm_f64le,pcm_u8",
              "--enable-decoder=pcm_s16le,pcm_f64le,pcm_u8",
              "--enable-muxer=pcm_s16le,pcm_f64le,pcm_u8,framecrc")


def build_library(out, core, native, cc, flags, local):
    out.mkdir(parents=True, exist_ok=True)
    for header in HERE.glob("*.h"):
        shutil.copyfile(header, out / header.name)
    conversion = core / "std/native/float_to_int.vive"
    phase_grants = (HERE.parents[1] / "avutil/rational/float.vive", conversion)
    groups = [(HERE / name, roots, (HERE / name, *(phase_grants if name == "sine.vive" else ())))
              for name, roots in ROOTS.items()]
    return archive_exports(out, native, core / "runtime", cc, "signal_sources.h",
                           "libvive_signal_sources.a", groups,
                           ("-O3", "-fno-math-errno", "-fno-signed-zeros", *flags),
                           asm_modules={HERE / "sine.vive": (conversion,)})


def library(out, native, cc, runtime):
    return build_library(out, runtime.parent, native, cc, (), False)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, COMPONENTS, build_library, version3=False,
                            programs=("ffmpeg",))
