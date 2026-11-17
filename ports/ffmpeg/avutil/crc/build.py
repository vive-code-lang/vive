from pathlib import Path
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("crc_init", "crc_lookup", "crc_update")


def library(link, compiler, cc, runtime):
    source = HERE / "crc.vive"
    return archive_exports(link, compiler, runtime, cc, HERE / "crc_vive.h", "libvive_crc.a",
                           ((source, (*ROOTS, "crc_init_builtin"), ()),),
                           asm_modules={source: (runtime.parent / "std/native/crc32.vive",)})
