"""Build the registered CRI ADX encoder and decoder."""
import argparse
import os
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from bsf import annexb_build

DEC = ("adx_start_packet", "adx_header", "adx_packet", "adx_decode_plane")
ENC = ("adx_encoder_setup", "adx_encode_packet", "adx_write_header", "adx_write_eof", "adx_encode_plane")
ROOTS = {"codec.vive": ("adx_coefficients", "adx_parse", *DEC, *ENC)}
FLAGS = ["--enable-decoder=adpcm_adx,pcm_s16le", "--enable-encoder=adpcm_adx,pcm_s16le",
         "--enable-parser=adx", "--enable-demuxer=adx,wav,pcm_s16le",
         "--enable-muxer=adx,wav,pcm_s16le", "--enable-filter=aresample,aformat,anull"]


def archive(link, core, native, cc, flags, local):
    return annexb_build.library(HERE, link, core, native, cc, flags, local,
                                ROOTS, "adx_surface.h", "VIVE_ADX_LOCAL")


def library(link, compiler, cc, runtime):
    return archive(link, runtime.parent, compiler, cc, (), False)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("stock", "vive"))
    parser.add_argument("--archive", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--core", type=Path, default=HERE.parents[3] / "core")
    parser.add_argument("--native", type=Path)
    parser.add_argument("--cc", default=os.environ.get("CC", "clang"))
    parser.add_argument("--sanitize", action="store_true")
    parser.add_argument("-j", dest="jobs", type=int, default=os.cpu_count())
    parser.set_defaults(local_exports=False)
    annexb_build.registered(parser.parse_args(), HERE, FLAGS, archive, version3=False)
