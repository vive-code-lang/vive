"""Build the registered amplitude and de-essing filters."""
from pathlib import Path
import shutil

from bsf import annexb_build

HERE = Path(__file__).resolve().parent
ROOTS = {"dcshift.vive": ("dcshift_threshold", "dcshift_row"), "contrast.vive": ("contrast_row",),
         "crusher.vive": ("crusher_config", "crusher_audio"), "frame.vive": ("amplitude_frame",),
         "../deesser/deesser.vive": ("deesser_init", "deesser_row")}
FILTERS = "--enable-filter=dcshift,acontrast,acrusher,deesser"
FORMATS = "pcm_s32le,pcm_f32le,pcm_f64le"
COMPONENTS = (FILTERS, "--enable-filter=aformat,aresample,asetnsamples,asplit,asendcmd,anull,anullsink",
              "--enable-demuxer=" + FORMATS, "--enable-decoder=" + FORMATS,
              "--enable-encoder=" + FORMATS, "--enable-muxer=" + FORMATS + ",framecrc")


def build_library(out, core, native, cc, flags, local):
    headers = tuple(h for h in HERE.glob("*.h") if h.name not in ("amplitude.h", "amplitude_adapter.h"))
    headers += tuple((HERE.parent / "deesser").glob("*.h"))
    cflags = ("-fno-math-errno", "-fno-signed-zeros", *flags)
    archive = annexb_build.library(HERE, out, core, native, cc, cflags, False, ROOTS,
                                   "amplitude.h", "VIVE_AMPLITUDE_LOCAL", extra_headers=headers)
    workers = out / "amplitude_workers"
    workers.mkdir(exist_ok=True)
    for source in (core / "runtime").glob("*.h"):
        shutil.copyfile(source, workers / source.name)
    for roots in ROOTS.values():
        for root in roots:
            unit = "vive_" + root + ".c"
            shutil.copyfile(out / unit, workers / unit)
    return archive


def library(out, native, cc, runtime):
    return build_library(out, runtime.parent, native, cc, (), False)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, COMPONENTS, build_library, version3=False, programs=("ffmpeg",))
