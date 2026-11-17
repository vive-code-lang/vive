"""Build LCEVC coded-bitstream syntax and field codecs."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
GROUPS = {
    "bitstream": ("read_mb", "write_mb"),
    "config": ("global", "sequence", "picture"),
    "payload": ("encoded", "additional", "filler"),
    "nal": ("nal",),
}
ROOTS = tuple("lcss_" + r for names in GROUPS.values() for r in names)


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    header = "vive_lcevc_syntax.h"
    for f in (header, "lcevc_syntax_adapter.h", "lcevc_syntax_template.h"):
        copyfile(HERE / f, out / f)
    copyfile(HERE / "members.inc", out / "lcevc_syntax_members.inc")
    groups = []
    for name, roots in GROUPS.items():
        source = HERE / (name + ".vive")
        grants = () if name == "bitstream" else tuple(dict.fromkeys((
            source, HERE / "fields.vive", HERE / "config.vive", HERE / "io.vive")))
        groups.append((source, tuple("lcss_" + r for r in roots), grants))
    return archive_exports(out, native, runtime, cc, header, "libvive_lcevc_syntax.a", groups)
