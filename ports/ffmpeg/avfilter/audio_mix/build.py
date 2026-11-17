"""Build the registered FFmpeg audio multiply and weighted mix filters."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from bsf import annexb_build

HERE = Path(__file__).resolve().parent
MULTIPLY = {"multiply.vive": ("amultiply_profile", "amultiply_row"), "multiply_activate.vive": ("amultiply_activate",)}
MIX = {
    "amix.vive": ("amix_activate", "amix_clear_time"),
    "amix_options.vive": ("amix_init", "amix_config", "amix_command", "amix_release_fifos"),
    "amix_precision.vive": ("amix_precision",),
    "amix_samples.vive": ("amix_accumulate", "amix_scales", "amix_reset_scales"),
}
FILTERS = "--enable-filter=amultiply,amix"
COMPONENTS = (FILTERS, "--enable-filter=aformat,aresample,asetnsamples,asetpts,asendcmd",
              "--enable-demuxer=pcm_f32le,pcm_f64le", "--enable-decoder=pcm_f32le,pcm_f64le",
              "--enable-encoder=pcm_f32le,pcm_f64le", "--enable-muxer=pcm_f32le,pcm_f64le,framecrc")


def build_library(out, core, native, cc, flags, local):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("audio_mix.h", "audio_mix_adapter.h", "audio_planes.h", "amix.h", "amix_adapter.h",
                 "amix_samples.h", "amix_precision.h"):
        copyfile(HERE / name, out / name)
    dsp = HERE.parents[1] / "avutil/float_dsp"
    copyfile(dsp / "planar_cpu.h", out / "planar_cpu.h")
    copyfile(dsp / "float_dsp_features.h", out / "float_dsp_features.h")
    grants = {
        "multiply.vive": (dsp / "maps.vive",),
        "amix_samples.vive": (dsp / "samples.vive",),
    }
    machine_modules = {
        HERE / "multiply.vive": tuple(dsp / name for name in ("x86.vive", "arm.vive", "power.vive")),
        HERE / "amix_samples.vive": (dsp / "arm.vive",),
    }
    groups = [(HERE / file, names, (HERE / file, *grants.get(file, ())))
              for file, names in (MULTIPLY | MIX).items()]
    return archive_exports(out, native, core / "runtime", cc, "audio_mix.h", "libvive_audio_mix.a",
                           groups, ("-O3", "-fno-fast-math", "-fno-math-errno", "-fno-signed-zeros",
                                    "-ffp-contract=off", *flags),
                           asm_modules=machine_modules)


def library(out, native, cc, runtime):
    return build_library(out, runtime.parent, native, cc, (), False)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, COMPONENTS, build_library, version3=False, programs=("ffmpeg",))
