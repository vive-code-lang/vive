"""Build the checked frame-header provider used by the three native VP6 decoders."""
from pathlib import Path
import shutil
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from avutil.local_exports import archive_exports, embed_exports

ROOTS = ("vp6_frame_header",)


def library(out, compiler, cc, runtime, *, sanitize=False, local=False):
    include = out / "include"
    include.mkdir(parents=True, exist_ok=True)
    for header in ("vive_vp6_header.h", "vp6_header_roots.h", "vp6_header_host.h"):
        shutil.copyfile(HERE / header, include / header)
    module = HERE / "header.vive"
    groups = [(module, ("vp6_frame_tag", *ROOTS), (module,))]
    flags = ("-fsanitize=address,undefined", "-fno-sanitize-recover=all",
             "-fno-omit-frame-pointer") if sanitize else ()
    archive = archive_exports(out, compiler, runtime, cc, "include/vive_vp6_header.h",
                              "libvive_vp6header.a", groups, flags)
    if local:
        embed_exports(include / "vp6_header_roots.h", compiler, runtime,
                      "VIVE_VP6_HEADER_LOCAL", "vive_vp6_header.h", [(module, ROOTS, (module,))])
    return archive
