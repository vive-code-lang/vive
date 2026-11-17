"""Build the registered Flite speech source with an explicitly selected Flite SDK."""
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports
from bsf import annexb_build

HERE = Path(__file__).resolve().parent
ROOTS = ("flite_file_text", "flite_init", "flite_uninit", "flite_chunk",
         "flite_formats", "flite_config", "flite_activate")
FILTER = "--enable-filter=flite"
COMPONENTS = ("--enable-libflite", FILTER, "--enable-filter=amix,aresample,aformat",
              "--enable-encoder=pcm_s16le", "--enable-muxer=pcm_s16le,framecrc")


def build_library(out, core, native, cc, flags, local):
    out.mkdir(exist_ok=True, parents=True)
    for name in ("flite_source.h", "flite_adapter.h"):
        shutil.copyfile(HERE / name, out / name)
    source = HERE / "flite.vive"
    return archive_exports(out, native, core / "runtime", cc, "flite_source.h",
                           "libvive_flite_source.a", ((source, ROOTS, (source,)),), flags)


def library(out, native, cc, runtime):
    return build_library(out, runtime.parent, native, cc, (), False)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, COMPONENTS, build_library,
                            version3=False, programs=("ffmpeg",))
