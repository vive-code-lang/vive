"""Build the checked G.728 decoder and its native arithmetic probe."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
PORT = HERE.parent
sys.path.insert(0, str(PORT))
from bsf import annexb_build
from celp.decoder_build import Caller, SpeechDecoder

CONTROL = ("g728_open", "g728_receive")
PACKET = ("g728_init", "g728_packet")
TABLES = ("g728_tables",)
FORMAT = ("g728_format_header", "g728_format_packet")
FLAGS = ("--enable-demuxer=g728", "--enable-decoder=g728",
         "--enable-encoder=pcm_f32le,pcm_s16le", "--enable-muxer=pcm_f32le,pcm_s16le,data",
         "--enable-filter=aresample,aformat")

control, model, packet = (HERE / f for f in ("decoder.vive", "model.vive", "packet.vive"))
math = (model, PORT / "celp/scalar_product.vive")
fmt = HERE / "format.vive"
decoder = SpeechDecoder(HERE, FLAGS,
    (Caller("libavcodec/g728dec", "g728", (control, CONTROL, (control,)), (*PACKET, *TABLES)),
     Caller("libavformat/g728dec", "g728_format", (fmt, FORMAT, (fmt,)))),
    ((model, TABLES, math),
     (packet, PACKET, (*math, PORT / "celp/backward.vive", PORT / "celp/synthesis.vive"))))
library = decoder.library
registered = decoder.registered

if __name__ == "__main__":
    registered(annexb_build.options(HERE, __doc__))
