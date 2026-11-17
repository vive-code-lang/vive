"""Build the registered Monkey's Audio demuxer's checked providers."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
GROUPS = (
    ("index", ("ape_format_probe", "ape_packet_prefix"), ()),
    ("packet", ("ape_read_packet", "ape_read_seek"), ("packet",)),
    ("header", ("ape_read_header", "ape_header_cookie"), ("reader", "table", "header")),
    ("table", ("ape_close_frames",), ("reader", "table")),
)
ROOTS = tuple(name for _, roots, _ in GROUPS for name in roots)


def library(out, native, cc, runtime):
    out.mkdir(exist_ok=True, parents=True)
    header = "ape_format_exports.h"
    for name in (header, "ape_header_registered.h", "ape_format_registered.h"):
        copyfile(HERE / name, out / name)
    groups = [(HERE / (module + ".vive"), names, [HERE / (owner + ".vive") for owner in grants])
              for module, names, grants in GROUPS]
    return archive_exports(out, native, runtime, cc, header, "libvive_ape_format.a", groups)
