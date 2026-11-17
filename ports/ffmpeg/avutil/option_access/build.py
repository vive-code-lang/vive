"""Build checked AVOption write admission and string/binary replacement."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
WRITE = ("ff_opt_write_target",)
TEXT = ("ff_opt_hex_view", "ff_opt_copy_view", "ff_opt_set_text", "ff_opt_set_hex", "ff_av_opt_binary")
ROOTS = WRITE + TEXT


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("vive_opt_access.h", "access_adapter.h"):
        copyfile(HERE / name, out / name)
    write, text = HERE / "write.vive", HERE / "text.vive"
    return archive_exports(out, compiler, runtime, cc, "vive_opt_access.h", "libvive_opt_access.a",
                           [(write, WRITE, (write,)), (text, TEXT, (write, text))])
