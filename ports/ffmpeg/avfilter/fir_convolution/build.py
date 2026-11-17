"""Build FFmpeg with the checked partitioned FIR convolution filter."""
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports
from bsf import annexb_build

HERE = Path(__file__).resolve().parent
ROOTS = {
    "configuration.vive": ("afir_init", "afir_close", "afir_formats", "afir_config", "afir_command",
                           "afir_ramp_f32", "afir_ramp_f64"),
    "schedule.vive": ("afir_activate",),
    "segments.vive": ("afir_segment_free",),
    "coefficients.vive": ("afir_convert_coeffs", "afir_copy_taps"),
    "kernels.vive": ("afir_copy", "afir_zero", "afir_shift", "afir_partition", "afir_channels"),
    "kernels/math.vive": tuple(f"afir_{operation}_{precision}"
                               for precision in ("f32", "f64")
                               for operation in ("gain", "scale", "input", "output", "add", "blend", "multiply")),
}
FILTER = "--enable-filter=afir"
COMPONENTS = (
    FILTER, "--enable-filter=afdelaysrc,afirsrc,hilbert,aevalsrc,aformat,aresample,asetnsamples,asetpts,asendcmd,anull,abuffer,abuffersink",
    "--enable-demuxer=pcm_f32le,pcm_f64le", "--enable-decoder=pcm_f32le,pcm_f64le",
    "--enable-encoder=pcm_f32le,pcm_f64le", "--enable-muxer=pcm_f32le,pcm_f64le,framecrc",
)


def build_library(out, core, native, cc, flags, local):
    out.mkdir(parents=True, exist_ok=True)
    for header in HERE.glob("*.h"):
        shutil.copyfile(header, out / header.name)
    conversion = core / "std/native/float_to_int.vive"
    dependencies = {"schedule.vive": (conversion,), "coefficients.vive": (HERE / "segments.vive",)}
    modules = [(HERE / file, names, (HERE / file, *dependencies.get(file, ())))
               for file, names in ROOTS.items()]
    return archive_exports(out, native, core / "runtime", cc, "fir_convolution.h",
                           "libvive_fir_convolution.a", modules,
                           ("-O3", "-fno-math-errno", "-fno-signed-zeros", *flags),
                           asm_modules={HERE / "schedule.vive": (conversion,)})


def library(out, native, cc, runtime):
    return build_library(out, runtime.parent, native, cc, (), False)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, COMPONENTS, build_library,
                            version3=False, programs=("ffmpeg",))
