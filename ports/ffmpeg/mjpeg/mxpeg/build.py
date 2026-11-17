"""Register the MxPEG marker, macroblock-completion, and reference-frame decoder."""
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports
from upstream.registration import checked_tables

HERE = Path(__file__).resolve().parent
ROOTS = ("mxpeg_init", "mxpeg_close", "mxpeg_frame", "mxpeg_accumulate")


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    for header in ("mxpeg_vive.h", "mxpeg_adapter.h"):
        shutil.copyfile(HERE / header, link / header)
    with (link / "mxpeg_keys.h").open("w") as out:
        for name in ("state", "event"):
            out.write(f"enum ViveMxpeg{name.capitalize()} {{\n")
            for key, _, data in checked_tables(compiler, HERE / (name + ".vive")):
                out.write(f"    {key.upper()} = {data[0]},\n")
            out.write("};\n")
    control = HERE / "decode.vive"
    groups = ((control, ROOTS[:3], (control,)), (HERE / "mask.vive", (ROOTS[3],), ()))
    return archive_exports(link, compiler, runtime, cc, "mxpeg_vive.h", "libvive_mxpeg.a", groups)
