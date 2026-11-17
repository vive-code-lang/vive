"""Build FFmpeg's registered audio frame information filter."""
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports
from bsf import annexb_build

HERE = Path(__file__).resolve().parent
ROOTS = ("ashowinfo_checksum", "ashowinfo_frame")
PCM = "pcm_u8,pcm_s16le,pcm_s32le,pcm_f32le,pcm_f64le"
COMPONENTS = ("--enable-filter=ashowinfo,aformat,asetnsamples,asetpts,aresample",
              "--enable-demuxer=" + PCM, "--enable-decoder=" + PCM, "--enable-encoder=" + PCM,
              "--enable-muxer=" + PCM + ",framecrc")


def build_library(out, core, native, cc, flags, local):
    source = HERE / "showinfo.vive"
    include = out / HERE.name
    include.mkdir(exist_ok=True, parents=True)
    for header in ("showinfo.h", "showinfo_adapter.h"):
        shutil.copyfile(HERE / header, include / header)
    return archive_exports(out, native, core / "runtime", cc, "ashowinfo/showinfo.h", "libvive_ashowinfo.a",
                           [(source, ROOTS, (source, core / "std/ambient_f32.vive"))], flags)


def library(out, native, cc, runtime):
    return build_library(out, runtime.parent, native, cc, (), False)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, COMPONENTS, build_library, version3=False, programs=("ffmpeg",))
