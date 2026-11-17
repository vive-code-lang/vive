"""Build the shared elementary-stream frame combiner for FFmpeg parsers."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
STORAGE = ("parser_carry", "parser_append", "parser_tail")
ROOTS = (*STORAGE, "parser_combine")


def library(out, compiler, cc, runtime):
    out.mkdir(exist_ok=True, parents=True)
    header = "parser_combine_vive.h"
    for name in (header, "parser_combine_adapter.h"):
        copyfile(HERE / name, out / name)
    driver = HERE / "combine.vive"
    groups = ((HERE / "storage.vive", STORAGE, ()), (driver, ("parser_combine",), (driver,)))
    return archive_exports(out, compiler, runtime, cc, header, "libvive_parser_combine.a",
                           groups, value_roots=("parser_tail", "parser_combine"))
