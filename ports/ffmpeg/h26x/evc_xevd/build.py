"""Build FFmpeg's EVC decoder adapter with an installed libxevd dependency."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build
from h26x.evc_mux.build import FLAGS as EVC_INPUTS

ROOTS = ("xevd_open", "xevd_receive", "xevd_close", "xevd_copy_plane")
FLAGS = (*EVC_INPUTS, "--enable-libxevd", "--enable-decoder=libxevd", "--enable-muxer=framemd5,rawvideo")


def library(out, native, cc, runtime, flags=()):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("vive_evc_xevd.h", "evc_xevd_adapter.h"):
        copyfile(HERE / name, out / name)
    decoder, plane = HERE / "decoder.vive", HERE / "plane.vive"
    return archive_exports(out, native, runtime, cc, "vive_evc_xevd.h", "libvive_evc_xevd.a",
                           [(decoder, ROOTS[:3], (decoder,)), (plane, (ROOTS[3], "xevd_threads"), ())], flags)


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, standalone, version3=False)
