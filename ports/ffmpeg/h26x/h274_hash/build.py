"""Register the H.274 decoded-picture hash implementation used by the VVC decoder."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build

LIFETIME = ("h274_hash_init", "h274_hash_close", "h274_hash_verify")
PLANES = ("h274_plane_crc", "h274_plane_sum", "h274_plane_md5")
FLAGS = ("--enable-parser=vvc", "--enable-decoder=vvc", "--enable-demuxer=vvc,mov",
         "--enable-encoder=rawvideo", "--enable-muxer=framecrc,rawvideo")


def library(out, native, cc, runtime, flags=()):
    headers = out / "h274_hash"
    headers.mkdir(exist_ok=True, parents=True)
    for name in ("vive_h274_hash.h", "adapter.h"):
        copyfile(HERE / name, headers / name)
    context = HERE / "context.vive"
    return archive_exports(out, native, runtime, cc, "h274_hash/vive_h274_hash.h", "libvive_h274_hash.a",
                           [(context, LIFETIME, (context,)), (HERE / "plane.vive", PLANES[:2], ()),
                            (HERE.parent / "hevc_frame_output/hash.vive", PLANES[2:], ())],
                           flags, procedures={"h274_plane_md5": "hevc_hash_plane"})


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, standalone, version3=False)
