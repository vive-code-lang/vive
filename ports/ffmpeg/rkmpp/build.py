"""Build checked Rockchip roots and their FFmpeg SDK adapters."""
from pathlib import Path
from shutil import copyfile
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from avutil.local_exports import archive_exports

def exports(source, modules, prefix, out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    name = "rkmpp_" + source.name
    header = "vive_" + name + ".h"
    copyfile(source / header, out / header)
    for path in source.glob("*_host.h"):
        copyfile(path, out / (prefix + "_" + path.name))
    groups = []
    for module, names in modules.items():
        file = source / (module + ".vive")
        groups.append((file, tuple(prefix + "_" + n for n in names), (file,)))
    return archive_exports(out, compiler, runtime, cc, header, "libvive_" + name + ".a", groups)
