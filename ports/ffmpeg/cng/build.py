"""Build the registered RFC 3389 encoder and decoder with the checked LPC and noise generator."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from celp.build import build_pole_probe

HERE = Path(__file__).resolve().parent
ENCODER = ("cng_encode",)
DECODER = ("cng_decoder_seed", "cng_decoder_flush", "cng_receive", "cng_decode_signal", "cng_decode_output")


def library(link, compiler, cc, runtime, *, cflags=()):
    link.mkdir(parents=True, exist_ok=True)
    lpc = HERE.parent / "lpc"
    for source, name in ((HERE / "vive_cng.h", "vive_cng.h"),
                         (HERE / "encode_adapter.h", "cng_encode_adapter.h"),
                         (HERE / "decode_adapter.h", "cng_decode_adapter.h"),
                         (lpc / "lpc_arithmetic.h", "lpc_arithmetic.h"),
                         (lpc / "lpc_rounding.h", "lpc_rounding.h")):
        copyfile(source, link / name)
    encode, decode = HERE / "encode.vive", HERE / "decode.vive"
    convert = runtime.parent / "std/native/float_to_int.vive"
    pole = HERE.parent / "celp/synthesis.vive"
    build_pole_probe(link, compiler, cc, runtime, cflags)
    groups = [(encode, ENCODER, (encode, lpc / "reflection.vive", lpc / "lpc_math.vive")),
              (decode, DECODER, (decode, pole, convert))]
    return archive_exports(link, compiler, runtime, cc, "vive_cng.h", "libvive_cng.a", groups,
                           ("-O3", "-fno-math-errno", "-fno-signed-zeros", *cflags),
                           asm_modules={encode: (lpc / "lpc_rvv.vive",), decode: (convert,)})
