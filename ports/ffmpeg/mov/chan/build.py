"""Build the shared QuickTime chan reader and writer for MOV, AIFF and CAF."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from upstream.registration import checked_tables

HERE = Path(__file__).resolve().parent
READ = ("qt_chan_read",)
WRITE = ("qt_chan_write",)


def native_registry(native, output):
    """Project the same ordered layout rows for native MOV codec preference lookup."""
    tables = {name: values for name, _, values in checked_tables(native, HERE / "layout.vive")}
    data = iter(tables["qt_chan_layouts"])
    lines = []
    for tag in data:
        lines.append(f"{{ .tag = {tag} }},")
        for _ in range(tag & 0xffff):
            channel = next(data)
            lines.append(f"{{ .id = {-1 if channel == 0xffffffff else channel} }},")
    output.write_text("\n".join(lines) + "\n")


def library(out, native, cc, runtime):
    include = out / "qt_chan"
    include.mkdir(parents=True, exist_ok=True)
    for name in ("abi.h", "read_host.h", "write_host.h"):
        copyfile(HERE / name, include / name)
    native_registry(native, include / "named.inc")
    groups = []
    for name, roots in (("read", READ), ("write", WRITE)):
        source = HERE / (name + ".vive")
        groups.append((source, roots, (source,)))
    return archive_exports(out, native, runtime, cc, "qt_chan/abi.h", "libvive_qt_chan.a", groups)
