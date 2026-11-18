from pathlib import Path

from avutil.local_exports import archive_exports
from . import Package

HERE = Path(__file__).resolve().parents[2] / "avutil/sha"
ROOTS = ("ff_sha_start", "ff_sha_feed", "ff_sha_finish")


def library(out, native, cc, runtime):
    source = HERE / "stream.vive"
    instructions = tuple(runtime.parent / "std/native" / f"sha{width}.vive" for width in (1, 256))
    return archive_exports(out, native, runtime, cc, "vive_sha.h", "libvive_sha.a",
                           [(source, ROOTS, ())], headers=(HERE / "sha_adapter.h",),
                           asm_modules={source: instructions}, generated_header=True)


package = Package("sha", "avutil/sha/ffmpeg.patch", "libavutil/sha", ROOTS, library, (),
                  additional_callers=(("libavutil/sha512", ROOTS),))
