"""Build the registered MLP and TrueHD decoder with checked PCM reconstruction."""
from pathlib import Path
import shutil

from avutil.local_exports import NativeLibrary
from bsf import annexb_build

HERE = Path(__file__).resolve().parent
ENTRY = ("mlp_decoder_open", "mlp_decoder_receive", "mlp_decoder_flush")
ROOTS = (*ENTRY, "mlp_pack")
FLAGS = (
    "--enable-parser=mlp", "--enable-bsf=truehd_core", "--enable-protocol=md5",
    "--enable-demuxer=mlp,truehd,wav,pcm_s16le,pcm_s32le",
    "--enable-muxer=mlp,truehd,wav,pcm_s16le,pcm_s32le,framemd5,framecrc,md5",
    "--enable-decoder=mlp,truehd,pcm_s16le,pcm_s32le",
    "--enable-encoder=mlp,truehd,pcm_s16le,pcm_s32le", "--enable-filter=aresample,aformat,anull",
)
GROUPS = (
    (HERE / "entry.vive", ENTRY, tuple(HERE / f"{name}.vive" for name in ("entry", "bits", "presentation", "render"))),
    (HERE / "dsp.vive", ("mlp_pack",), ()),
)
BACKEND = NativeLibrary(HERE, "vive_mlp_decode.h", "mlp_decode_adapter.h", "VIVE_MLP_DECODE_LOCAL",
                        "libvive_mlp_decode.a", GROUPS)


def library(out, core, native, cc, cflags=(), local_exports=False):
    archive = BACKEND.build(out, core, native, cc, local_exports, flags=cflags)
    shutil.copyfile(HERE / "mlp_decode_messages.h", out / "mlp_decode_messages.h")
    return archive


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, library, feature="mlp-decode", unit="mlpdec",
                            groups={"entry.vive": ENTRY, "dsp.vive": ("mlp_pack",)}, version3=False)
