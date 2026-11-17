"""Build and inline the binary16 conversions shared by libavutil, libswscale and libavcodec."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports, embed_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("ffhalf_widen_tables", "ffhalf_narrow_tables")


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    copyfile(HERE / "vive_half_tables.h", out / "vive_half_tables.h")
    adapter = out / "vive_half_inline.h"
    adapter.write_text("#include FF_VIVE_HALF_LOCAL\n#undef FF_VIVE_HALF_LOCAL\n")
    tables, casts = HERE / "tables.vive", HERE / "native.vive"
    embed_exports(adapter, native, runtime, "FF_VIVE_HALF_LOCAL", "vive_half_tables.h",
                  [(tables, ("ffhalf_widen_lookup", "ffhalf_narrow_lookup"), False),
                   (casts, ("ffhalf_native_widen", "ffhalf_native_narrow"), True)])
    adapter.write_text("#ifndef FF_VIVE_HALF_INLINE_H\n#define FF_VIVE_HALF_INLINE_H\n" +
                       adapter.read_text() + "#endif\n")
    return archive_exports(out, native, runtime, cc, "vive_half_tables.h", "libvive_half_tables.a",
                           [(tables, ROOTS, ())])
