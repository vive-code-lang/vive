"""Register MPEG video run/level decoding, prediction, and coefficient reconstruction."""
from pathlib import Path
from avutil.local_exports import NativeLibrary
from . import Package

HERE = Path(__file__).resolve().parents[2] / "mpeg12/blocks"
SLICE = ("mpeg12_decode_mb", "mpeg12_decode_texture")
TRAVERSAL = ("mpeg12_slice_open", "mpeg12_export_motion", "mpeg12_slice_reset", "mpeg12_slice_increment", "mpeg12_slice_row")
COMMON = ("mpeg12_decode_block", "mpeg12_rl_cells")
IPU = ("mpeg12_ipu_fit", "mpeg12_ipu_start", "mpeg12_ipu_mb", "mpeg12_ipu_plane", "mpeg12_ipu_end", "mpeg12_default_matrix")
STREAM = ("mpeg12_ipu_marker", "mpeg12_ipu_header")
ROOTS = SLICE + TRAVERSAL + COMMON
LIBRARY = NativeLibrary(HERE, "vive_mpeg12_blocks.h", "mpeg12_blocks_adapter.h", "VIVE_MPEG12_BLOCKS_LOCAL",
                        "libvive_mpeg12_blocks.a", ((HERE / "slice.vive", ROOTS, ()), (HERE / "ipu.vive", IPU, ()),
                                                       (HERE / "ipu_stream.vive", STREAM, ())),
                        host_headers=("mpeg12_slice_adapter.h", "mpeg12_ipu_adapter.h"))


def library(out, compiler, cc, runtime, *, local_exports=False):
    return LIBRARY.build(out, runtime.parent, compiler, cc, local_exports)


package = Package("mpeg12-blocks", "mpeg12/blocks/ffmpeg.patch", "libavcodec/mpeg12dec", SLICE + TRAVERSAL + IPU,
                  library, ("--enable-decoder=mpeg1video,mpeg2video,ipu", "--enable-parser=mpegvideo,ipu",
                            "--enable-demuxer=mpegvideo,ipu"),
                  additional_callers=(("libavcodec/mpeg12", COMMON), ("libavcodec/ipu_parser", STREAM[:1]),
                                      ("libavformat/ipudec", STREAM[1:])))
