"""Build the public parser, packet clock and output metadata propagation."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
LIFECYCLE = ("parser_open", "parser_close", "parser_fetch", "parser_process")
ROOTS = ("parser_accept", *LIFECYCLE)


def library(out, compiler, cc, runtime):
    out.mkdir(exist_ok=True, parents=True)
    header = "parser_clock.h"
    for name in (header, "parser_clock_adapter.h"):
        copyfile(HERE / name, out / name)
    lifecycle = HERE / "lifecycle.vive"
    return archive_exports(out, compiler, runtime, cc, header, "libvive_parser_clock.a",
                           [(HERE / "clock.vive", ("parser_accept",), ()),
                            (lifecycle, LIFECYCLE, (lifecycle,))])
