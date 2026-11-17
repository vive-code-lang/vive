"""Build the optional registered FFmpeg SOFAlizer with a system or task-local libmysofa."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from bsf import annexb_build

HERE = Path(__file__).resolve().parent
HEADPHONE = HERE.parent / "headphone"
ROOTS = {
    "setup.vive": ("sofalizer_above", "sofalizer_init", "sofalizer_config", "sofalizer_measurement", "sofalizer_ir", "sofalizer_overrides"),
    "signal.vive": ("sofalizer_time", "sofalizer_frequency"),
    "frame.vive": ("sofalizer_activate",),
}
FILTER = "--enable-filter=sofalizer"
COMPONENTS = ("--enable-libmysofa", FILTER, "--enable-filter=asetnsamples,aresample,aformat",
              "--enable-demuxer=pcm_f32le,wav", "--enable-decoder=pcm_f32le,pcm_s16le",
              "--enable-encoder=pcm_f32le", "--enable-muxer=pcm_f32le,framecrc")


def build_library(out, core, native, cc, flags, local):
    out.mkdir(parents=True, exist_ok=True)
    for header in (*HERE.glob("*.h"), HEADPHONE / "headphone_time.h"):
        copyfile(header, out / header.name)
    fir = HEADPHONE / "time.vive"
    signal = HERE / "signal.vive"
    groups = [(HERE / "setup.vive", ROOTS["setup.vive"], (HERE / "setup.vive", HEADPHONE / "gain.vive")),
              (signal, ROOTS["signal.vive"], (signal, fir, HEADPHONE / "spectrum.vive")),
              (HERE / "frame.vive", ROOTS["frame.vive"], (HERE / "frame.vive",))]
    return archive_exports(out, native, core / "runtime", cc, "sofalizer.h", "libvive_sofalizer.a",
                           groups, ("-O3", *flags), asm_modules={signal: (fir,)})


def library(out, native, cc, runtime):
    return build_library(out, runtime.parent, native, cc, (), False)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, COMPONENTS, build_library, programs=("ffmpeg",), version3=False)
