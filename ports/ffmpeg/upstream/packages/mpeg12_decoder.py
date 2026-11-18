"""Register the MPEG-1/2 decoder's picture, sequence, GOP and matrix syntax."""
from pathlib import Path
from avutil.local_exports import NativeLibrary
from . import Package

HERE = Path(__file__).resolve().parents[2] / "mpeg12/decoder"
SYNTAX = ("mpeg12_picture_fields", "mpeg12_sequence_ext", "mpeg12_sequence_display", "mpeg12_display_positions",
         "mpeg12_picture_coding", "mpeg12_sequence_fields", "mpeg12_quant_extension", "mpeg12_default_matrices",
         "mpeg12_gop_fields")
USERDATA = ("mpeg12_user_tags", "mpeg12_caption_plan", "mpeg12_caption_write")
DISPATCH = ("mpeg12_chunk", "mpeg12_slice_y", "mpeg12_slice_admit", "mpeg12_field_plan")
PARAMS = ("mpeg12_sample_aspect", "mpeg12_output_format", "mpeg12_reconfigure", "mpeg12_stream_timing",
          "mpeg12_output_frame", "mpeg12_packet_kind")
ROOTS = SYNTAX + USERDATA + DISPATCH + PARAMS
STD = HERE.parents[3] / "core/std"
FLOAT_CONVERSION = STD / "native/float_to_int.vive"
FLOATS = ((HERE / "../../avutil/rational/float.vive").resolve(), FLOAT_CONVERSION, STD / "ambient_f64.vive")
LIBRARY = NativeLibrary(HERE, "vive_mpeg12_decoder.h", "mpeg12_decoder_adapter.h", "VIVE_MPEG12_DECODER_LOCAL",
                        "libvive_mpeg12_decoder.a", ((HERE / "sequence.vive", SYNTAX, ()),
                                                       (HERE / "userdata.vive", USERDATA, ()),
                                                       (HERE / "dispatch.vive", DISPATCH, ()),
                                                       (HERE / "parameters.vive", PARAMS, FLOATS)),
                        host_headers=("mpeg12_userdata_adapter.h", "mpeg12_dispatch_adapter.h", "mpeg12_parameters_adapter.h"),
                        asm_modules={HERE / "parameters.vive": (FLOAT_CONVERSION,)})


def library(out, compiler, cc, runtime, *, local_exports=False):
    return LIBRARY.build(out, runtime.parent, compiler, cc, local_exports)


package = Package("mpeg12-decoder", "mpeg12/decoder/ffmpeg.patch", "libavcodec/mpeg12dec", ROOTS, library,
                  ("--enable-decoder=mpeg1video,mpeg2video", "--enable-parser=mpegvideo", "--enable-demuxer=mpegvideo,mpegts"))
