"""Build the registered HEVC packet dispatcher and receive callback."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build
from h26x.hevc_parser.build import FLAGS

PACKET = ("hevc_copy_rpu", "hevc_setup_index")
RECEIVE = ("hevc_receive",)
ROOTS = PACKET + RECEIVE


def library(out, native, cc, runtime, flags=()):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("vive_hevc_decode.h", "hevc_decode_job.h", "hevc_decode_packet.h", "hevc_decode_receive.h"):
        copyfile(HERE / name, out / name)
    packet, receive = HERE / "packet.vive", HERE / "receive.vive"
    return archive_exports(out, native, runtime, cc, "vive_hevc_decode.h", "libvive_hevc_decode.a",
                           [(packet, PACKET, (packet,)), (receive, RECEIVE, (packet, receive))], flags)


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, standalone, version3=False)
