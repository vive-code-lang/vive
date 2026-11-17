"""Build QuickTime chan reading and layout selection for CAF, AIFF and MOV."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
READ = "qt_chan_read"
CHOOSE = "qt_chan_choose"
WRITE = "qt_chan_write"
ATOM = "qt_chan_atom"


def library(out, native, cc, runtime):
    include = out / "qt_chan"
    include.mkdir(parents=True, exist_ok=True)
    groups = []
    copyfile(HERE / "abi.h", include / "abi.h")
    for name, root in (("read", READ), ("select", CHOOSE), ("write", WRITE), ("emit", ATOM)):
        source = HERE / (name + ".vive")
        header = name + "_host.h"
        copyfile(HERE / header, include / header)
        groups.append((source, (root,), (source,)))
    return archive_exports(out, native, runtime, cc, "qt_chan/abi.h", "libvive_qt_chan.a", groups)
