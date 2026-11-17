"""Build the registered ASR filter against the installed PocketSphinx SDK."""
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports
from bsf import annexb_build

HERE = Path(__file__).resolve().parent
FILTER = "--enable-filter=asr"
REGISTERED_ROOTS = ("asr_init", "asr_formats", "asr_start", "asr_frame", "asr_close")
ROOTS = ("asr_rate_bits", *REGISTERED_ROOTS)
COMPONENTS = ("--enable-pocketsphinx", FILTER, "--enable-filter=ametadata,asetnsamples,asetpts,asettb,aformat,aresample",
              "--enable-demuxer=pcm_s16le", "--enable-decoder=pcm_s16le", "--enable-encoder=pcm_s16le",
              "--enable-muxer=pcm_s16le,framecrc")


def build_library(out, core, native, cc, flags, local):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("pocketsphinx_asr.h", "pocketsphinx_adapter.h"):
        shutil.copyfile(HERE / name, out / name)
    source = HERE / "asr.vive"
    return archive_exports(out, native, core / "runtime", cc, "pocketsphinx_asr.h",
                           "libvive_pocketsphinx_asr.a", ((source, ROOTS, (source,)),), flags)


def library(out, native, cc, runtime):
    return build_library(out, runtime.parent, native, cc, (), False)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, COMPONENTS, build_library, feature="pocketsphinx-asr",
                            programs=("ffmpeg",), version3=False)
