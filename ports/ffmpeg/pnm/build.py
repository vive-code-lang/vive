"""Build FFmpeg with the checked Netpbm family of codecs."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from bsf import annexb_build

FAMILY = "pbm,pgm,ppm,pam,pgmyuv,pfm,phm"
FLAGS = ["--enable-parser=pnm", "--enable-decoder=" + FAMILY + ",rawvideo",
         "--enable-encoder=" + FAMILY, "--enable-demuxer=image2,image2pipe,rawvideo",
         "--enable-muxer=image2,image2pipe,rawvideo,framecrc,null"]
HEADER = {"header.vive": ("netpbm_header", "netpbm_parse_boundary", "netpbm_parse_remaining")}
LAYOUT = {"layout.vive": ("netpbm_row", "netpbm_image", "netpbm_plane"),
          "planes.vive": ("netpbm_readable", "netpbm_writable", "netpbm_disjoint")}
ENCODE = {"encode.vive": ("netpbm_put_header", "netpbm_encode_row")}
DECODE = {"decode.vive": ("netpbm_decode_row",)}
GROUPS = HEADER | LAYOUT | ENCODE | DECODE
rows = LAYOUT["layout.vive"]
encoder = (*rows, *ENCODE["encode.vive"], "netpbm_readable")
decoder = (*rows, *DECODE["decode.vive"], "netpbm_writable", "netpbm_disjoint")
CALLERS = {"pnm": HEADER["header.vive"][:1], "pnm_parser": HEADER["header.vive"][1:],
           "pnmenc": encoder, "pamenc": encoder, "pnmdec": decoder}


def library(out, core, native, cc, cflags=(), local_exports=False):
    headers = [*HERE.glob("pnm_*_adapter.h"), HERE.parent / "avutil/encoder_planes.h",
               HERE.parent / "avutil/decoder_planes.h"]
    if local_exports:
        headers.extend(core / "runtime" / name for name in ("ieee.h", "ieee_control.h", "ieee_lanes.h"))
    return annexb_build.library(HERE, out, core, native, cc, cflags, local_exports,
                                GROUPS, "pnm_vive.h", "VIVE_PNM_LOCAL", extra_headers=headers)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, library, version3=False)
    if args.mode == "vive":
        for caller, roots in CALLERS.items():
            annexb_build.check_registered_exports(args.out / "vive", caller, {caller: roots}, args.local_exports)
