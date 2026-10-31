"""Build the registered BMP parser and codecs in the original FFmpeg programs."""
from pathlib import Path
import shutil
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from bsf import annexb_build

PARSER = {"parser.vive": ("bmp_parse_frame",)}
ENCODER = {"encode.vive": ("bmp_encode_depth", "bmp_encode_layout", "bmp_encode_header",
                            "bmp_encode_palette", "bmp_encode_rows")}
DECODER = {"decode_header.vive": ("bmp_decode_header", "bmp_decode_format", "bmp_decode_layout"),
           "rows.vive": ("bmp_decode_palette", "bmp_decode_rows", "bmp_alpha_present", "bmp_blank_rows"),
           "rle.vive": ("bmp_decode_rle",)}
GROUPS = PARSER | ENCODER | DECODER
FLAGS = ["--enable-parser=bmp", "--enable-decoder=bmp,rawvideo,pgmyuv",
         "--enable-encoder=bmp", "--enable-demuxer=image2,image2pipe,rawvideo",
         "--enable-muxer=image2,image2pipe,rawvideo,framecrc,crc,null"]


def library(out, core, native, cc, cflags=(), local_exports=False):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("parser_adapter.h", "encode_adapter.h", "decode_adapter.h"):
        shutil.copyfile(HERE/name, out/name)
    return annexb_build.library(HERE, out, core, native, cc, cflags, local_exports,
                                GROUPS, "bmp_vive.h", "VIVE_BMP_LOCAL")


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, library)
    if args.mode == "vive":
        for unit, groups in (("bmp_parser", PARSER), ("bmpenc", ENCODER), ("bmp", DECODER)):
            annexb_build.check_registered_exports(args.out/"vive", unit, groups, args.local_exports)
