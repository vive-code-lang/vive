"""Build the registered Sorenson Video 3 packet/stream decoder."""
import argparse
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from bsf import annexb_build
from svq3_decoder.build import FLAGS

ROOTS = {
    "headers.vive": ("svq3_envelope", "svq3_unpack", "svq3_slice_syntax", "svq3_slice_modes",
                     "svq3_seqh", "svq3_sequence_size", "svq3_sequence_flags", "svq3_watermark",
                     "svq3_dequant", "svq3_mb_type_code"),
    "start.vive": ("svq3_start", "svq3_row_layout", "svq3_end"),
    "frame.vive": ("svq3_frame", "svq3_offsets", "svq3_references", "svq3_blank"),
}


def library(out, core, native, cc, cflags=(), local_exports=False):
    extra = (HERE / "svq3_header_host.h", HERE / "svq3_start_host.h", HERE / "svq3_frame_host.h",
             HERE.parent / "bitstream/state.h")
    return annexb_build.library(HERE, out, core, native, cc, cflags, local_exports, ROOTS,
                                "svq3_stream.h", "VIVE_SVQ3_STREAM_LOCAL", extra_headers=extra)


if __name__ == "__main__":
    zlib = argparse.ArgumentParser(add_help=False)
    zlib.add_argument("--without-zlib", action="store_true")
    support, sys.argv[1:] = zlib.parse_known_args()
    a = annexb_build.options(HERE, __doc__)
    flag = "--disable-zlib" if support.without_zlib else "--enable-zlib"
    imports = {file: tuple(n for n in names if n != "svq3_watermark" or not support.without_zlib)
               for file, names in ROOTS.items()}
    annexb_build.registered(a, HERE, (*FLAGS, flag), library, unit="svq3", groups=imports, version3=False)
