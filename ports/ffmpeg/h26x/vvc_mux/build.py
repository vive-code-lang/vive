"""Build the Surface VVC configuration writer and registered container muxers."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build

FLAGS = ("--enable-parser=vvc,aac", "--enable-decoder=vvc,aac", "--enable-demuxer=vvc,mov,matroska,flv,mpegts",
         "--enable-muxer=mov,mp4,matroska,flv,vvc,framecrc,framemd5,rawvideo",
         "--enable-bsf=vvc_mp4toannexb,extract_extradata")
RECORD = ("vvc_mux_configuration", "vvc_mux_sample", "vvc_mux_sample_buffer", "vvc_mux_units")


def library(out, native, cc, runtime, flags=()):
    from h26x.vvc_mux.parameters.build import prepare as parameters
    from h26x.vvc_mux.writer.build import prepare as writer
    out.mkdir(parents=True, exist_ok=True)
    for name in ("vive_vvc_mux.h", "vvc_mux_adapter.h"):
        copyfile(HERE / name, out / name)
    copyfile(HERE.parent / "mux_sample_adapter.h", out / "h26x_mux_sample.h")
    record = HERE / "record.vive"
    return archive_exports(out, native, runtime, cc, "vive_vvc_mux.h", "libvive_vvc_mux.a",
                           [(record, (*RECORD, "vvc_mux_group"), (record,)), *parameters(out), *writer(out)], flags)


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, standalone, version3=False)
