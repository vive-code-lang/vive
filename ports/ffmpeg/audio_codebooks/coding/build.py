"""Static Huffman, quantization, speech and spectral tables in native FFmpeg."""
from pathlib import Path
from audio_codebooks.images import materialize

HERE = Path(__file__).resolve().parent
# A release source, its normal object and every component that compiles it.
UNITS = {
    "dcahuff.c": ("dcahuff", ("DCA_DECODER", "DCA_ENCODER")),
    "vorbis_enc_data.h": ("vorbisenc", ("VORBIS_ENCODER",)),
    "wmavoice_data.h": ("wmavoice", ("WMAVOICE_DECODER",)),
    "wmadata.h": ("wma", ("WMAV1_DECODER", "WMAV2_DECODER", "WMAV1_ENCODER", "WMAV2_ENCODER",
                          "WMAPRO_DECODER", "XMA1_DECODER", "XMA2_DECODER")),
    "wmaprodata.h": ("wmaprodec", ("WMAPRO_DECODER", "XMA1_DECODER", "XMA2_DECODER")),
    "atrac1data.h": ("atrac1", ("ATRAC1_DECODER",)),
    "atrac3data.h": ("atrac3", ("ATRAC3_DECODER", "ATRAC3AL_DECODER")),
    "atrac3plus_data.h": ("atrac3plus", ("ATRAC3P_DECODER", "ATRAC3PAL_DECODER")),
    "amrnbdata.h": ("amrnbdec", ("AMRNB_DECODER",)),
    "amrwbdata.h": ("amrwbdec", ("AMRWB_DECODER",)),
    "evrcdata.h": ("evrcdec", ("EVRC_DECODER",)),
    "cookdata.h": ("cook", ("COOK_DECODER",)),
}


def library(out, native, cc, runtime):
    return materialize(out / "audio_coding_tables", native, (HERE / Path(f).with_suffix(".vive") for f in UNITS))
