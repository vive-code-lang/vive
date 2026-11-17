"""Registered G.722, G.726 and G.726LE ADPCM codecs."""
from adpcm.telephony.g722 import build as g722
from adpcm.telephony.g726 import build as g726
from . import Package, external_archive, roots

packages = (
    Package("g722", "adpcm/telephony/g722/ffmpeg.patch", "libavcodec/g722dec",
            g722.DECODER, external_archive(g722.library), tuple(g722.FLAGS),
            additional_callers=(("libavcodec/g722enc", g722.ENCODER),)),
    Package("g726", "adpcm/telephony/g726/ffmpeg.patch", "libavcodec/g726",
            roots(g726.ROOTS), external_archive(g726.library), tuple(g726.FLAGS)),
)
