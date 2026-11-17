"""Build AVC container configuration in real FFmpeg muxers."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build

RECORD = ("avcc_convert", "avcc_annexb_plan", "avcc_annexb_write", "avcc_write_record")
ROOTS = (*RECORD, "avcc_sps")
FLAGS = ("--enable-muxer=mov,mp4,matroska,flv", "--enable-demuxer=h264,mov",
         "--enable-decoder=h264", "--enable-parser=h264", "--enable-bsf=extract_extradata")


def library(out, native, cc, runtime, flags=()):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("vive_avcc.h", "avcc_adapter.h"):
        copyfile(HERE / name, out / name)
    config = HERE / "config.vive"
    return archive_exports(out, native, runtime, cc, "vive_avcc.h", "libvive_avcc.a",
                           [(config, RECORD, (config,)), (HERE / "sps.vive", ("avcc_sps",), ())], flags)


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, standalone, version3=False)
