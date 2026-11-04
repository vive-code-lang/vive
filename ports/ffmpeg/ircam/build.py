"""Build the registered IRCAM input and output callbacks."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
INPUT = ("ircam_probe", "ircam_order", "ircam_open")
OUTPUT = ("ircam_put_header",)


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("vive_ircam.h", "ircam_input.h", "ircam_output.h"):
        copyfile(HERE / name, out / name)
    header = HERE / "header.vive"
    demux = HERE / "demux.vive"
    return archive_exports(out, native, runtime, cc, "vive_ircam.h", "libvive_ircam.a",
                           [(header, INPUT[:2] + OUTPUT, ()), (demux, INPUT[2:], (demux, HERE.parents[2] / "core/std/ambient_f32.vive"))])
