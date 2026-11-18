"""Build the Surface HEVC container record writer in its original muxers."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build

FLAGS = ("--enable-parser=hevc,aac", "--enable-decoder=hevc,aac", "--enable-demuxer=hevc,mov,matroska,flv,mpegts",
         "--enable-muxer=mov,mp4,matroska,flv,hevc,framecrc,framemd5,rawvideo",
         "--enable-bsf=hevc_mp4toannexb,extract_extradata")
RECORD = ("hevc_mux_configuration", "hevc_mux_arrays", "hevc_mux_sample", "hevc_mux_sample_buffer", "hevc_mux_units")
WRITE = ("hevc_mux_write",)


def library(out, native, cc, runtime, flags=()):
    from h26x.hevc_mux.parameters.build import prepare
    out.mkdir(parents=True, exist_ok=True)
    for name in ("vive_hevc_mux.h", "hevc_mux_adapter.h", "hevc_mux_io.h"):
        copyfile(HERE / name, out / name)
    copyfile(HERE.parent / "mux_sample_adapter.h", out / "h26x_mux_sample.h")
    record, writer = HERE / "record.vive", HERE / "serialize.vive"
    return archive_exports(out, native, runtime, cc, "vive_hevc_mux.h", "libvive_hevc_mux.a",
                           [(record, (*RECORD, "hevc_mux_group"), (record,)), (writer, WRITE, (writer,)),
                            *prepare(out)], flags)


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, standalone, version3=False)
