"""Build the registered RealAudio Lossless decoder."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from avutil.local_exports import NativeLibrary
from bsf import annexb_build

ROOTS = ("ralf_build", "ralf_open", "ralf_flush", "ralf_packet", "ralf_blocks")
FLAGS = ("--enable-demuxer=rm", "--enable-decoder=ralf", "--enable-protocol=md5",
         "--enable-muxer=pcm_s16le,framecrc,md5", "--enable-filter=aresample")
HOST = HERE/"host.vive"
DECODER = HERE/"decoder.vive"
GROUPS = ((HERE/"books.vive", (ROOTS[0],), ()), (DECODER, ROOTS[1:4], (DECODER, HOST)),
          (HERE/"blocks.vive", ROOTS[4:], (HOST,)))
LIBRARY = NativeLibrary(HERE, "ralf_exports.h", "ralf_adapter.h", "VIVE_RALF_LOCAL",
                        "libvive_ralf.a", GROUPS)

def build(out, core, native, cc, cflags=(), local_exports=False):
    return LIBRARY.build(out, core, native, cc, local_exports, flags=cflags)

if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, build, unit="ralf", groups={"ralf": ROOTS}, version3=False)
