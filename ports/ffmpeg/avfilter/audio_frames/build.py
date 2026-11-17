"""Build the checked asetnsamples, asetrate and apad filters."""
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports
from bsf import annexb_build

HERE = Path(__file__).resolve().parent
ROOTS = {"format": ("af_format_init", "af_format_query"), "copy": ("af_copy_frame",),
         "size": ("af_size_activate",),
         "rate": ("af_rate_formats", "af_rate_clock", "af_rate_frame"),
         "pad": ("af_pad_init", "af_pad_config", "af_pad_activate")}
FILTERS = "--enable-filter=asetnsamples,asetrate,apad,acopy,aformat"
PCM = "pcm_u8,pcm_s16le,pcm_f32le"
COMPONENTS = (FILTERS, "--enable-filter=asettb,asendcmd,asetpts,aresample,aformat",
              "--enable-demuxer=" + PCM, "--enable-decoder=" + PCM,
              "--enable-muxer=framecrc," + PCM, "--enable-encoder=" + PCM)


def build_library(out, core, native, cc, flags, local=False):
    out.mkdir(exist_ok=True, parents=True)
    includes = out / "vive_audio_frames"
    includes.mkdir(exist_ok=True)
    for header in HERE.glob("*.h"):
        shutil.copyfile(header, includes / header.name)
    source = HERE / "frames.vive"
    groups = [(source, tuple(root for entries in ROOTS.values() for root in entries), (source,))]
    return archive_exports(out, native, core / "runtime", cc, "vive_audio_frames/audio_frames.h",
                           "libvive_audio_frames.a", groups, flags)


def library(out, native, cc, runtime):
    return build_library(out, runtime.parent, native, cc, ())


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, COMPONENTS, build_library, version3=False, programs=("ffmpeg",))
