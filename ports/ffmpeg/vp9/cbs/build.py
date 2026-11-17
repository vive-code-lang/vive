from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports

GROUPS = {"fragment": (("vp9_cbs_split", "vp9_cbs_assemble", "vp9_cbs_payload", "vp9_cbs_reset_refs"), "fragment"),
          "numbers": (("vp9_cbs_number",), "numbers"), "header": (("vp9_cbs_frame", "vp9_cbs_index"), "fields")}
ROOTS = tuple(root for names, _ in GROUPS.values() for root in names)


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    header = "vp9_cbs.h"
    for name in (header, "vp9_cbs_fragment.h", "vp9_cbs_syntax.h"):
        copyfile(HERE / name, out / name)
    copyfile(HERE / "members.inc", out / "vp9_cbs_members.inc")
    return archive_exports(out, compiler, runtime, cc, header, "libvive_vp9_cbs.a",
                           [(HERE / (module + ".vive"), roots, (HERE / (trust + ".vive"),))
                            for module, (roots, trust) in GROUPS.items()])
