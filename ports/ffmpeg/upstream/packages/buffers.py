"""AVBuffer references and the pool that lends and recycles their payloads."""
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports
from . import Package

AVUTIL = Path(__file__).resolve().parents[2] / "avutil"
BUFFER = tuple("buffer_" + name for name in (
    "attach", "create", "clone", "unref", "writable", "alloc", "make_writable", "resize", "replace"))
BYTES = ("buffer_copy", "buffer_zero")
POOL = tuple("pool_" + name for name in ("init", "uninit", "return", "get", "opaque"))


def archive(directory, groups, procedures=None):
    def library(link, compiler, cc, runtime):
        link.mkdir(parents=True, exist_ok=True)
        source = AVUTIL / directory
        header = f"vive_{directory}.h"
        shutil.copyfile(source / header, link / header)
        modules = [(source / filename, names, (source / filename,) if foreign else ())
                   for filename, names, foreign in groups]
        return archive_exports(link, compiler, runtime, cc, header, f"libvive_{directory}.a",
                               modules, procedures=procedures)
    return library


packages = (
    Package("buffer-pool", "avutil/buffer_pool/ffmpeg.patch", "libavutil/buffer", POOL,
            archive("buffer_pool", (("pool.vive", POOL + ("pool_last_release",), True),),
                    {"pool_return": "pool_return_entry"}), ()),
    Package("buffer", "avutil/buffer/ffmpeg.patch", "libavutil/buffer", BUFFER + BYTES,
            archive("buffer", (("buffer.vive", BUFFER, True), ("bytes.vive", BYTES, False))), ()),
)
