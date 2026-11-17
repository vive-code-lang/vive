"""Build the AAC encoder's psychoacoustic model in FFmpeg."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2]))
from avutil.local_exports import archive_exports
from bsf import annexb_build

ROOTS = ("aac_psy_init", "aac_psy_end", "aac_psy_window", "aac_psy_analyze", "aac_psy_threshold")
FLAGS = ("--enable-encoder=aac,pcm_s16le,rawvideo", "--enable-decoder=aac,aac_fixed,pcm_s16le,pcm_f32le,pcm_s24le",
         "--enable-muxer=adts,wav,pcm_s16le,framecrc,framemd5,md5",
         "--enable-demuxer=aac,wav,pcm_f32le,pcm_s16le", "--enable-parser=aac",
         "--enable-protocol=file,pipe", "--enable-filter=aresample,aformat,anull")


def library(out, native, cc, runtime, flags=()):
    out.mkdir(exist_ok=True, parents=True)
    copyfile(HERE / "vive_aac_psy.h", out / "vive_aac_psy.h")
    for part in ("init", "window", "analysis"):
        copyfile(HERE / (part + "_adapter.h"), out / ("vive_aac_psy_" + part + ".h"))
    init, window, analysis, thresholds, math = (HERE / (part + ".vive") for part in
                                               ("init", "window", "analysis", "thresholds", "math"))
    groups = [(init, ROOTS[:2], (init, math)), (window, ROOTS[2:3], (window,)),
              (analysis, ROOTS[3:4], (analysis, thresholds, math)),
              (thresholds, ("aac_psy_reduction", "aac_psy_threshold"), (thresholds, math))]
    return archive_exports(out, native, runtime, cc, "vive_aac_psy.h", "libvive_aac_encoder_psy.a", groups, flags)


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    (args.out / args.mode / "fftools/resources").mkdir(parents=True, exist_ok=True)
    annexb_build.registered(args, HERE, FLAGS, standalone, version3=False, feature="aac-encoder-psy")
