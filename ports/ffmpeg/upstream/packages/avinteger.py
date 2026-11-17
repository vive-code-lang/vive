"""FFmpeg's by-value, eight-limb AVInteger arithmetic."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from . import Package

HERE = Path(__file__).resolve().parents[2] / "avutil/integer"
ROOTS = tuple("avint_" + op for op in ("add", "sub", "mul", "cmp", "log2", "shift", "divmod", "from64", "to64"))


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in ("vive_avinteger.h", "vive_avinteger_adapter.h"):
        copyfile(HERE / header, out / header)
    return archive_exports(out, compiler, runtime, cc, "vive_avinteger.h", "libvive_avinteger.a",
                           ((HERE / "integer.vive", ROOTS, ()),))


package = Package("avinteger", "avutil/integer/ffmpeg.patch", "libavutil/integer", ROOTS, library)
