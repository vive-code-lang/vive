"""Build the registered RealAudio 1.0 encoder and decoder."""
from pathlib import Path
import shutil
import sys

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path.insert(0, str(PORT))
from avutil.local_exports import archive_exports, embed_exports
from bsf import annexb_build
from celp.build import build_pole_probe

DECODER = ("ra144_receive", "ra144_samples")
ENCODER = ("ra144_encode", "ra144_submit")
FLAGS = ("--enable-demuxer=rm,wav,pcm_s16le", "--enable-decoder=ra_144,pcm_s16le",
         "--enable-encoder=ra_144,pcm_s16le", "--enable-muxer=rm,wav,pcm_s16le,framecrc,md5",
         "--enable-protocol=md5", "--enable-filter=aresample,atrim")

def build(out, core, native, cc, cflags=(), local_exports=False):
    out.mkdir(exist_ok=True, parents=True)
    decoder, encoder = HERE/"decoder", HERE/"encoder"
    decode, submit, fit = decoder/"decoder.vive", encoder/"submit.vive", encoder/"frame.vive"
    codec = ((decode, DECODER, (decode,)),)
    encode = ((fit, ENCODER[:1], (encoder/"search.vive", PORT/"celp/synthesis.vive", PORT/"lpc/lpc_math.vive")),
              (submit, ENCODER[1:], (submit,)))
    asm = {fit: (PORT/"lpc/lpc_rvv.vive",)}
    for side, groups in ((decoder, codec), (encoder, encode)):
        label = side.name
        header = "ra144_" + label + "_exports.h"
        adapter = out/("ra144_" + label + "_adapter.h")
        shutil.copyfile(side/"exports.h", out/header)
        shutil.copyfile(side/"adapter.h", adapter)
        if local_exports:
            embed_exports(adapter, native, core/"runtime", "VIVE_RA144_" + label.upper() + "_LOCAL",
                          header, groups, asm_modules=asm)
    shutil.copyfile(HERE/"exports.h", out/"ra144_exports.h")
    for name in ("lpc_arithmetic.h", "lpc_rounding.h"):
        shutil.copyfile(PORT/"lpc"/name, out/name)
    build_pole_probe(out, native, cc, core/"runtime", cflags)
    return archive_exports(out, native, core/"runtime", cc, "ra144_exports.h", "libvive_ra144.a",
                           (*codec, *encode), ("-O3", "-fno-math-errno", "-fno-signed-zeros", *cflags),
                           asm_modules=asm)

if __name__ == "__main__":
    from upstream.packages.audio_queue import package as clock
    from upstream.packages.lpc import package as lpc
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, build, unit="ra144dec", groups={"decoder": DECODER},
                           version3=False, companions=(clock, lpc))
    if args.mode == "vive":
        annexb_build.check_registered_exports(args.out/"vive", "ra144enc", {"encoder": ENCODER}, args.local_exports)
