"""Build the registered H.261, H.263 and H.263+ RTP receivers in FFmpeg."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build
from h26x.rtp_h261_h263.build import FLAGS as SENDER_FLAGS

PICTURE = ("rtp_legacy_receive", "rtp_legacy_close")
MODERN = ("rtp_h263_modern_packet", "rtp_h263_restore")
FLAGS = (*SENDER_FLAGS, "--enable-network", "--enable-demuxer=rtp,sdp",
         "--enable-protocol=rtp,udp", "--enable-muxer=framemd5")


def library(out, native, cc, runtime, flags=()):
    out.mkdir(parents=True, exist_ok=True)
    for h in HERE.glob("*.h"):
        copyfile(h, out / h.name)
    picture, modern = HERE / "assembly.vive", HERE / "modern.vive"
    return archive_exports(out, native, runtime, cc, "vive_rtp_legacy_receive.h", "libvive_rtp_h261_h263_receive.a",
                           [(picture, PICTURE, (picture,)), (modern, (*MODERN, "rtp_h263_modern_header"), (modern,))], flags)


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, standalone, version3=False)
