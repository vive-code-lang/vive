"""Build the checked quantization and Huffman marker readers in FFmpeg's original MJPEG decoder."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from bsf import annexb_build
from bsf.mjpegadump.build import FLAGS

GROUPS = {"segment.vive": ("jpeg_marker_length", "jpeg_restart"),
          "scan.vive": ("jpeg_find_marker", "jpeg_unescape", "jpeg_unescape_ls"),
          "quant.vive": ("jpeg_quant_header", "jpeg_quant_values"),
          "huffman.vive": ("jpeg_huff_header", "jpeg_huff_save")}


def library(out, core, native, cc, cflags=(), local_exports=False):
    return annexb_build.library(HERE, out, core, native, cc, cflags, local_exports, GROUPS,
                                "tables_vive.h", "VIVE_MJPEG_TABLES_LOCAL")


if __name__ == "__main__":
    annexb_build.registered(annexb_build.options(HERE, __doc__), HERE,
                            [*FLAGS, "--enable-demuxer=mxg", "--enable-decoder=mxpeg,jpegls"], library,
                            unit="mjpegdec", groups=GROUPS)
