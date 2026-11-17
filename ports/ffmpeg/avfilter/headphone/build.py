"""Build the registered time- and frequency-domain headphone renderer."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from bsf import annexb_build

HERE = Path(__file__).resolve().parent
ROOTS = {
    "gain.vive": ("headphone_gain_exponent",),
    "setup.vive": ("headphone_map", "headphone_init", "headphone_layout", "headphone_formats", "headphone_uninit"),
    "coefficients.vive": ("headphone_coefficients", "headphone_ir_samples"),
    "time.vive": ("headphone_time",),
    "frequency.vive": ("headphone_frequency",),
    "frame.vive": ("headphone_activate",),
}
FILTER = "--enable-filter=headphone"
OPTIONS = (FILTER, "--enable-filter=asetnsamples,aformat,aresample,asetpts,asplit,atrim",
           "--enable-demuxer=pcm_f32le,wav", "--enable-muxer=pcm_f32le,framecrc,wav",
           "--enable-encoder=pcm_f32le,pcm_s16le", "--enable-decoder=pcm_f32le,pcm_s16le")


def build_library(out, core, native, cc, flags, local):
    out.mkdir(parents=True, exist_ok=True)
    for header in HERE.glob("*.h"):
        copyfile(header, out / header.name)
    groups = [(HERE / source, names,
               (HERE / source, HERE / "spectrum.vive") if source == "frequency.vive" else (HERE / source,))
              for source, names in ROOTS.items()]
    fir = HERE / "time.vive"
    return archive_exports(out, native, core / "runtime", cc, "headphone.h", "libvive_headphone.a",
                           groups, ("-O3", *flags), asm_modules={fir: (fir,)})


def library(out, native, cc, runtime):
    return build_library(out, runtime.parent, native, cc, (), False)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, OPTIONS, build_library, version3=False, programs=("ffmpeg",))
