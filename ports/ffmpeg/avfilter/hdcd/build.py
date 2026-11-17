"""Build FFmpeg's registered HDCD decoder with checked Surface workers."""
from pathlib import Path

from avfilter.registered_build import filter_library
from bsf import annexb_build

HERE = Path(__file__).resolve().parent
GROUPS = {"driver": ("hdcd_init", "hdcd_config", "hdcd_summary", "hdcd_query", "hdcd_frame"),
          "process": ("hdcd_process",), "samples": ("hdcd_unpack",)}
ROOTS = tuple(root for roots in GROUPS.values() for root in roots)
FILTER = "--enable-filter=hdcd"
PCM = "pcm_s16le,pcm_s24le,pcm_s32le,pcm_f32le"
OPTIONS = (FILTER, "--enable-filter=asetnsamples,asetpts,aformat,aresample,asplit,anull,anullsink",
           "--enable-demuxer=" + PCM + ",wav,flac,wv", "--enable-decoder=" + PCM + ",flac,wavpack",
           "--enable-muxer=" + PCM + ",framecrc,md5,null", "--enable-encoder=" + PCM)


def build_library(out, core, native, cc, flags, local):
    trusted = tuple(HERE / (name + ".vive") for name in ("samples", "detector", "driver", "process"))
    groups = [(HERE / (name + ".vive"), roots, trusted) for name, roots in GROUPS.items()]
    return filter_library(HERE, out, native, cc, core / "runtime", groups,
                          ("hdcd.h", "adapter.h", "log.h", "LICENSE.upstream"), flags)


def library(out, native, cc, runtime):
    return build_library(out, runtime.parent, native, cc, (), False)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, OPTIONS, build_library, version3=False, programs=("ffmpeg",))
