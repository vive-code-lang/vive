"""Build the registered Original Sound Quality decoder and demuxer."""
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from avutil.local_exports import archive_exports, embed_exports
from bsf import annexb_build

DECODER = ("osq_decoder_open", "osq_decoder_receive", "osq_decoder_flush", "osq_decoder_close")
BLOCK = ("osq_decode_block", "osq_output_plane", "osq_copy")
FORMAT = ("osq_probe", "osq_read_header")
CODEC_ROOTS = (*DECODER, *BLOCK)
FORMAT_ROOTS = (*FORMAT, "osq_copy")
FLAGS = ("--enable-demuxer=osq", "--enable-decoder=osq", "--enable-protocol=md5",
         "--enable-encoder=pcm_u8,pcm_s16le,pcm_s32le", "--enable-muxer=pcm_u8,pcm_s16le,pcm_s32le,framecrc,md5",
         "--enable-filter=aresample")


def group(module, names):
    source = HERE / (module + ".vive")
    return source, names, (source,)


def build(out, core, native, cc, cflags=(), local_exports=False):
    out.mkdir(parents=True, exist_ok=True)
    header = "osq_exports.h"
    decoder = out/"osq_decode_adapter.h"
    format = out/"osq_format_adapter.h"
    for name in (decoder.name, format.name, header):
        shutil.copyfile(HERE/name, out/name)
    shutil.copyfile(HERE.parent/"bitstream/state.h", out/"osq_bit_state.h")
    code = (group("decoder", DECODER), group("block", BLOCK))
    demux = group("format", FORMAT)
    if local_exports:
        embed_exports(decoder, native, core/"runtime", "VIVE_OSQ_DECODER_LOCAL", header, code)
        embed_exports(format, native, core/"runtime", "VIVE_OSQ_FORMAT_LOCAL", header,
                      (demux, group("block", ("osq_copy",))))
    return archive_exports(out, native, core/"runtime", cc, header, "libvive_osq.a", (*code, demux), cflags)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, build, version3=False)
    if args.mode == "vive":
        for path, roots in (("libavcodec/osq.o", CODEC_ROOTS), ("libavformat/osq.o", FORMAT_ROOTS)):
            output = subprocess.check_output(["nm", "-u", args.out/"vive"/path], text=True)
            imports = {line.split()[-1].lstrip("_") for line in output.splitlines() if line.split()}
            expected = set() if args.local_exports else {"vive_" + root for root in roots}
            if {name for name in imports if name.startswith("vive_osq_")} != expected:
                raise ValueError(f"unexpected registered OSQ roots in {path}")
