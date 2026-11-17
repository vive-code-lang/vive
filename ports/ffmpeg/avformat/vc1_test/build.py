"""Build FFmpeg's registered VC-1 test bitstream reader and writer."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build

READ = ("vc1_test_probe", "vc1_test_read_header", "vc1_test_read_packet")
WRITE = ("vc1_test_write_header", "vc1_test_write_packet", "vc1_test_write_trailer")
FLAGS = ("--enable-demuxer=vc1t", "--enable-muxer=vc1t,framecrc,framemd5", "--enable-decoder=wmv3")


def library(out, native, cc, runtime, flags=()):
    out.mkdir(exist_ok=True, parents=True)
    for header in ("vive_vc1_test.h", "rcv_input.h", "rcv_output.h"):
        copyfile(HERE / header, out / header)
    sources = [(HERE / file, roots, (HERE / file,)) for file, roots in (("read.vive", READ), ("write.vive", WRITE))]
    return archive_exports(out, native, runtime, cc, "vive_vc1_test.h", "libvive_vc1_test.a", sources, flags)


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, standalone, version3=False)
