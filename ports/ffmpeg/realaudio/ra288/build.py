"""Build the checked RealAudio 28.8 decoder and its native arithmetic probe."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path.insert(0, str(PORT))
from bsf import annexb_build
from celp.decoder_build import Caller, SpeechDecoder

CONTROL = ("ra288_open", "ra288_receive")
PACKET = ("ra288_packet",)
FLAGS = ("--enable-demuxer=rm", "--enable-decoder=ra_288",
         "--enable-encoder=pcm_f32le,pcm_s16le", "--enable-muxer=pcm_f32le,pcm_s16le,data",
         "--enable-filter=aresample,aformat")

control, packet = (HERE / f for f in ("decoder.vive", "packet.vive"))
decoder = SpeechDecoder(HERE, FLAGS,
    (Caller("libavcodec/ra288", "ra288", (control, CONTROL, (control,)), PACKET),),
    ((packet, PACKET, (HERE / "block.vive", PORT / "celp/backward.vive",
                       PORT / "celp/scalar_product.vive", PORT / "celp/synthesis.vive")),))
library = decoder.library
registered = decoder.registered

if __name__ == "__main__":
    registered(annexb_build.options(HERE, __doc__))
