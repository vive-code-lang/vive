"""Build the registered FFmpeg affine-projection audio filter."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from bsf import annexb_build

HERE = Path(__file__).resolve().parent
FRAMES = ("aap_formats", "aap_config", "aap_close", "aap_activate", "aap_slice")
SAMPLES = ("aap_row", "aap_init_rows")
FILTERS = "--enable-filter=aap"
COMPONENTS = (FILTERS, "--enable-filter=aformat,asetnsamples,asetpts,aresample,asendcmd",
              "--enable-demuxer=pcm_f32le,pcm_f64le", "--enable-decoder=pcm_f32le,pcm_f64le",
              "--enable-encoder=pcm_f32le,pcm_f64le", "--enable-muxer=pcm_f32le,pcm_f64le,framecrc")


def build_library(out, core, native, cc, flags, local):
    out.mkdir(parents=True, exist_ok=True)
    dsp = HERE.parents[1] / "avutil/float_dsp"
    for header in (HERE / "aap.h", HERE / "aap_adapter.h", HERE.parent / "paired_frame_adapter.h",
                   dsp / "float_dsp_features.h"):
        copyfile(header, out / header.name)
    frames, samples = HERE / "frames.vive", HERE / "samples.vive"
    return archive_exports(out, native, core / "runtime", cc, "aap.h", "libvive_affine_projection.a",
                           ((frames, FRAMES, (frames, HERE.parent / "paired_frames.vive")),
                            (samples, SAMPLES, (samples, HERE / "matrix.vive", dsp / "dot.vive"))),
                           ("-O3", "-fno-math-errno", "-fno-signed-zeros", *flags),
                           asm_modules={samples: tuple(dsp / f for f in ("dot.vive", "arm.vive", "rvv.vive"))})


def library(out, native, cc, runtime):
    return build_library(out, runtime.parent, native, cc, (), False)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, COMPONENTS, build_library, version3=False, programs=("ffmpeg",))
