"""Shared VP3/Theora/VP4 geometry, quantizers, superblocks, modes and motion syntax."""
from vp3.decoder.build import ROOTS, library
from . import Package, external_archive

package = Package(
    "vp3-decoder", "vp3/decoder/ffmpeg.patch", "libavcodec/vp3",
    tuple(root for root in ROOTS if root not in {"vp4_macroblocks", "vp3_sync"}), external_archive(library),
    ("--enable-decoder=vp3,vp4,theora", "--enable-demuxer=avi,ogg,matroska"),
    configured_roots=(("CONFIG_VP4_DECODER", "vp4_macroblocks"), ("HAVE_THREADS", "vp3_sync")),
)
