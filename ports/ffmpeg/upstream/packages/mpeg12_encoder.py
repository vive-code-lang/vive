"""Register MPEG-1/2 encoder syntax, motion, coefficients and configuration."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import NativeLibrary
from . import Package

HERE = Path(__file__).resolve().parents[2] / "mpeg12/encoder"
BLOCKS = ("mpeg12_mb_header", "mpeg12_mb_texture", "mpeg12_ac_costs", "mpeg12_search_costs")
HEADERS = ("mpeg12_write_sequence", "mpeg12_write_picture", "mpeg12_write_slice")
OPTIONS = ("mpeg12_encoder_rate", "mpeg12_admit", "mpeg12_rebalance", "mpeg12_finish_options")
RATE = ("mpeg12_relative_rate",)
RUN_LEVEL = ("ff_rl_index",)
ROOTS = BLOCKS + HEADERS + OPTIONS
STD = HERE.parents[3] / "core/std"
FLOATS = (HERE / "headers.vive", STD / "ambient_f32.vive", STD / "ambient_f64.vive")
LIBRARY = NativeLibrary(HERE, "vive_mpeg12_encoder.h", "mpeg12_encoder_adapter.h", "VIVE_MPEG12_ENCODER_LOCAL",
                        "libvive_mpeg12_encoder.a", ((HERE / "macroblock.vive", BLOCKS, ()),
                                                    (HERE / "headers.vive", HEADERS, FLOATS),
                                                    (HERE / "options.vive", OPTIONS + RATE, ()),
                                                    (HERE.parents[1] / "bitstream/rl_index.vive", RUN_LEVEL, ())))


def library(out, compiler, cc, runtime, *, local_exports=False):
    out.mkdir(parents=True, exist_ok=True)
    copyfile(HERE / "mpeg12_init_adapter.h", out / "mpeg12_init_adapter.h")
    return LIBRARY.build(out, runtime.parent, compiler, cc, local_exports)


package = Package("mpeg12-encoder", "mpeg12/encoder/ffmpeg.patch", "libavcodec/mpeg12enc",
                  ROOTS, library, ("--enable-encoder=mpeg1video,mpeg2video", "--enable-decoder=mpeg1video,mpeg2video",
                                   "--enable-muxer=mpeg1video,mpeg2video", "--enable-demuxer=mpegvideo"),
                  additional_callers=(("libavcodec/mpeg12framerate", RATE), ("libavcodec/rl", RUN_LEVEL)))
