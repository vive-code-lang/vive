"""Registered still-image pipe demuxers and the raw elementary-stream muxers."""
from imagepipe import build as imagepipe
from rawformat.encode import build as rawenc
from . import Package, roots


def image_readers(link, compiler, cc, runtime):
    return imagepipe.library(link, runtime.parent, cc, native=compiler)


def raw_writers(link, compiler, cc, runtime):
    return rawenc.library(link, runtime.parent, cc, native=compiler)


raw_muxers = (
    "ac3,adx,aptx,aptx_hd,avs2,avs3,cavsvideo,codec2raw,data,dfpwm,dirac,dnxhd,dts,eac3,"
    "g722,g723_1,g726,g726le,gsm,h261,h263,h264,vvc,hevc,evc,m4v,mjpeg,mlp,mp2,mpeg1video,"
    "mpeg2video,obu,rawvideo,sbc,truehd,vc1"
)
packages = (
    Package("imagepipe", "imagepipe/ffmpeg.patch", "libavformat/img2dec", roots(imagepipe.MODULES),
            image_readers, tuple(flag for flag in imagepipe.FLAGS if flag.startswith("--enable-") and "=" in flag)),
    Package("rawenc", "rawformat/encode/ffmpeg.patch", "libavformat/rawenc",
            ("rawenc_packet", "rawenc_filter", "rawenc_data_streams", "rawenc_adx_trailer"),
            raw_writers, ("--enable-muxer=" + raw_muxers,)),
)
