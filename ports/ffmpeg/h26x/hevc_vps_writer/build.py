"""Build the HEVC VPS serializer compiled into FFmpeg's Quick Sync encoder."""
from pathlib import Path
from shutil import copyfile
import sys
import subprocess

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build

ROOTS = ("hevc_write_vps",)
FLAGS = ("--enable-parser=hevc", "--enable-decoder=hevc", "--enable-demuxer=hevc",
         "--enable-encoder=rawvideo", "--enable-muxer=framecrc")


def library(out, native, cc, runtime, flags=()):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("vive_hevc_vps_writer.h", "vps_writer_adapter.h"):
        copyfile(HERE / name, out / name)
    source = HERE / "encode.vive"
    return archive_exports(out, native, runtime, cc, "vive_hevc_vps_writer.h",
                           "libvive_hevc_vps_writer.a", [(source, ROOTS, (source,))], flags)


if __name__ == "__main__":
    def build(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, build, version3=False)
    subprocess.run(["make", "-f", "Makefile", "-f", HERE / "client.mk", "libavcodec/hevc/ps_enc.o"],
                   cwd=args.out.resolve() / args.mode, check=True)
