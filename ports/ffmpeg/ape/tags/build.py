"""Build shared APEv2 metadata processing inside libavformat."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
GROUPS = {"read": ("ape_tag_read",), "write": ("ape_tag_key", "ape_tag_write")}
ROOTS = tuple(name for group in GROUPS.values() for name in group)


def library(out, native, cc, runtime):
    out.mkdir(exist_ok=True, parents=True)
    for name in ("ape_tag_exports.h", "ape_tag_host.h"):
        copyfile(HERE / name, out / name)
    groups = [(HERE / (module + ".vive"), roots, (HERE / (module + ".vive"),))
              for module, roots in GROUPS.items()]
    return archive_exports(out, native, runtime, cc, "ape_tag_exports.h", "libvive_ape_tags.a", groups)
