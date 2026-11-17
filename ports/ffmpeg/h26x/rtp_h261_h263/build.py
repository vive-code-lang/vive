"""Build the registered H.261 and H.263 RTP senders in pinned FFmpeg."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build

H261 = ("rtp_h261_picture",)
H263 = ("rtp_h263_picture", "rtp_h263_boundary")
RFC2190 = ("rtp_h263_rfc2190",)
FLAGS = ("--enable-muxer=rtp,h261,h263,framecrc", "--enable-demuxer=h261,h263,rawvideo",
         "--enable-parser=h261,h263", "--enable-encoder=h261,h263,h263p",
         "--enable-decoder=h261,h263,rawvideo")


def library(out, native, cc, runtime, flags=()):
    out.mkdir(parents=True, exist_ok=True)
    for header in HERE.glob("*.h"):
        copyfile(header, out / header.name)
    io, picture, legacy = (HERE / n for n in ("wire.vive", "picture.vive", "rfc2190.vive"))
    return archive_exports(out, native, runtime, cc, "vive_rtp_h261_h263.h", "libvive_rtp_h261_h263.a",
                           [(io, ("rtp_h263_boundary",), (io,)), (picture, (H261[0], H263[0]), (picture, io)),
                            (legacy, RFC2190, (legacy, io))], flags)


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, standalone, version3=False)
