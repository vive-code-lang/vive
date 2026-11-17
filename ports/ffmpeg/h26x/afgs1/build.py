"""Build FFmpeg's AFGS1 parameter-set reader and film-grain apply dispatcher."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build

SETS = ("afgs1_parse", "afgs1_attach", "afgs1_reset")
IMAGE = ("afgs1_format", "afgs1_apply")
FLAGS = ("--enable-parser=hevc,vvc", "--enable-decoder=hevc,vvc", "--enable-demuxer=hevc,vvc,mov,mpegts",
         "--enable-bsf=extract_extradata", "--enable-encoder=rawvideo", "--enable-muxer=framecrc,framemd5,rawvideo")


def library(out, native, cc, runtime, flags=()):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("vive_afgs1.h", "afgs1_adapter.h", "scaling_abi.h", "scaling_adapter.h"):
        copyfile(HERE / name, out / name)
    copyfile(HERE.parent / "bit_context.h", out / "h26x_bit_context.h")
    sets, scaling, image = (HERE / (n + ".vive") for n in ("sets", "scaling", "apply"))
    return archive_exports(out, native, runtime, cc, "vive_afgs1.h", "libvive_afgs1.a",
                           [(sets, SETS, (sets, scaling)), (image, IMAGE, (image,))], flags)


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, standalone, version3=False)
