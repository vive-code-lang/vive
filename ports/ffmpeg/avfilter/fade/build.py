"""Build checked afade and acrossfade into the registered FFmpeg filters."""
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports
from bsf import annexb_build

HERE = Path(__file__).resolve().parent
ROOTS = {"frame.vive": ("fade_valid_window", "fade_config", "fade_frame"),
         "row.vive": ("fade_row",), "cross.vive": ("fade_cross_init", "fade_cross_activate")}
FILTERS = "--enable-filter=afade,acrossfade"
PCM = "pcm_s16le,pcm_s32le,pcm_f32le,pcm_f64le"
COMPONENTS = (FILTERS, "--enable-filter=aformat,asetnsamples,aresample,asplit,anullsink,asendcmd,asetpts",
              "--enable-demuxer=wav," + PCM, "--enable-decoder=" + PCM,
              "--enable-encoder=" + PCM, "--enable-muxer=wav,framecrc," + PCM)


def build_library(out, core, native, cc, flags, local):
    out.mkdir(exist_ok=True, parents=True)
    for header in HERE.glob("*.h"):
        shutil.copyfile(header, out / header.name)
    conversion = core / "std/native/float_to_int.vive"
    groups = []
    for source, roots in ROOTS.items():
        module = HERE / source
        dependency = "gain.vive" if source == "row.vive" else "ownership.vive"
        grants = (module, HERE / dependency, conversion) if source == "row.vive" else (module, HERE / dependency)
        groups.append((module, roots, grants))
    return archive_exports(out, native, core / "runtime", cc, "fade.h", "libvive_fade.a",
                           groups, ("-O3", "-fno-math-errno", "-fno-signed-zeros", *flags),
                           asm_modules={HERE / "row.vive": (conversion,)})


def library(out, native, cc, runtime):
    return build_library(out, runtime.parent, native, cc, (), False)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, COMPONENTS, build_library, version3=False, programs=("ffmpeg",))
