"""Build and register the checked lookahead audio limiter."""
from pathlib import Path
import shutil
from avutil.local_exports import archive_exports
from bsf import annexb_build

HERE = Path(__file__).resolve().parent
ROOTS = {"setup.vive": ("limiter_init", "limiter_config", "limiter_uninit"),
         "frame.vive": ("limiter_frame", "limiter_request", "limiter_crop"),
         "engine.vive": ("limiter_audio",)}
FILTERS = "--enable-filter=alimiter"
OPTIONS = (FILTERS, "--enable-filter=aresample,aformat,asetnsamples,asplit,asendcmd,asetpts,asettb",
           "--enable-demuxer=pcm_f64le,pcm_s16le,wav", "--enable-decoder=pcm_f64le,pcm_s16le",
           "--enable-muxer=pcm_f64le,pcm_s16le,wav,framecrc", "--enable-encoder=pcm_f64le,pcm_s16le,rawvideo")


def build_library(out, core, native, cc, flags, local):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("limiter_adapter.h", "vive_limiter.h"):
        shutil.copyfile(HERE / name, out / name)
    groups = [(HERE / source, names,
               (HERE / source, core / "std/ambient_f64.vive") if source == "engine.vive" else (HERE / source,))
              for source, names in ROOTS.items()]
    return archive_exports(out, native, core / "runtime", cc, "vive_limiter.h", "libvive_limiter.a",
                           groups, ("-O3", "-fno-fast-math", *flags))


def library(out, native, cc, runtime):
    return build_library(out, runtime.parent, native, cc, (), False)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, OPTIONS, build_library, version3=False, programs=("ffmpeg",))
