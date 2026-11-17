"""JPEG marker and JPEG-LS coding procedures used by FFmpeg's registered codecs."""
from mjpeg.jpegls_golomb import build as golomb
from mjpeg.jpegls_sample import build as sample
from mjpeg.jpegls_state import build as state
from mjpeg.mjpeg_tables import build as tables
from . import Package, external_archive, roots


packages = (
    Package("jpegls-golomb", "mjpeg/jpegls_golomb/ffmpeg.patch", "libavcodec/jpeglsdec",
            ("jls_golomb_k", "jls_regular_decode"), external_archive(golomb.library),
            ("--enable-decoder=jpegls", "--enable-encoder=jpegls"),
            additional_callers=(("libavcodec/jpeglsenc", ("jls_golomb_k", "jls_regular_encode")),)),
    Package("jpegls-sample", "mjpeg/jpegls_sample/ffmpeg.patch", "libavcodec/jpeglsdec",
            roots(sample.GROUPS), external_archive(sample.library), ("--enable-decoder=jpegls",)),
    Package("jpegls-state", "mjpeg/jpegls_state/ffmpeg.patch", "libavcodec/jpegls",
            roots(state.GROUPS), external_archive(state.library),
            ("--enable-decoder=jpegls", "--enable-encoder=jpegls")),
    Package("mjpeg-tables", "mjpeg/mjpeg_tables/ffmpeg.patch", "libavcodec/mjpegdec",
            roots(tables.GROUPS), external_archive(tables.library),
            ("--enable-decoder=mjpeg,mjpegb,mxpeg,jpegls", "--enable-demuxer=mxg",
             "--enable-parser=mjpeg"),
            native_patches=("../../upstream/mjpeg-copy-bits-tail.patch",)),
)
