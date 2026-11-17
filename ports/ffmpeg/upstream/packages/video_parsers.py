"""Video stream readers and the checked H.264 and VP8 prediction callbacks."""
import sys

from av1_obu import build as av1
from dnxhd import build as dnxhd
from h264_mc_luma import native_build as qpel
from prores.parser import build as prores
from vp8 import native_build as vp8
from vp9.parser import build as vp9

from . import Package, external_archive


packages = (
    Package("av1-obu", "av1_obu/ffmpeg.patch", "libavcodec/av1_parse",
            ("av1_obu_header_value", "av1_obu_payload_bits"), external_archive(av1.library),
            ("--enable-decoder=av1", "--enable-parser=av1", "--enable-demuxer=av1,obu",
             "--enable-muxer=mp4,matroska"),
            additional_callers=(
                ("libavformat/av1", ("av1_config_header", "av1_config_next", "av1_config_prefix",
                                     "av1_config_record", *av1.filters, "av1_obu_payload_bits", "av1_sequence_payload",
                                     "av1_sequence_unit")),
                ("libavformat/av1dec", ("av1_annexb_probe", "av1_obu_probe", "av1_sized_obu_header")),
            )),
    Package("dnxhd", "dnxhd/ffmpeg.patch", "libavcodec/dnxhd_parser", ("dnxhd_frame_end",),
            external_archive(dnxhd.library),
            ("--enable-parser=dnxhd", "--enable-decoder=dnxhd", "--enable-encoder=dnxhd",
             "--enable-demuxer=dnxhd", "--enable-muxer=mov,dnxhd"),
            additional_callers=(
                ("libavcodec/dnxhddec", ("dnxhd_decode_rows", "dnxhd_header_prefix",
                                         "dnxhd_row_offset", "dnxhd_scale_weights")),
                ("libavcodec/dnxhdenc", ("dnxhd_encoder_layout", "dnxhd_write_header")),
                ("libavformat/dnxhddec", ("dnxhd_probe",)),
                ("libavformat/movenc", ("dnxhd_header_prefix",)),
            )),
    Package("prores-parser", "prores/parser/ffmpeg.patch", "libavcodec/prores_parser",
            prores.values, external_archive(prores.library), ("--enable-parser=prores",)),
    Package("vp9-parser", "vp9/parser/ffmpeg.patch", "libavcodec/vp9_parser",
            vp9.values, external_archive(vp9.library), ("--enable-parser=vp9",)),
    Package("vp8-dsp", "vp8/register.patch", "libavcodec/vp8dsp",
            vp8.NAMES if sys.byteorder == "little" else vp8.NAMES[:2],
            vp8.library, ("--enable-decoder=vp8", "--enable-demuxer=ivf")),
    Package("h264-mc-luma", "h264_mc_luma/register.patch", "libavcodec/h264qpel",
            qpel.NAMES, qpel.library,
            ("--enable-decoder=h264,rv30,rv40,snow", "--enable-encoder=snow"),
            additional_callers=(("libavcodec/snow", qpel.NAMES),)),
)
