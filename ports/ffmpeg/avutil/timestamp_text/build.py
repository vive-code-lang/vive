"""Build timestamp text and retain the upstream translation unit's floating policy."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports, embed_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("ff_timestamp_text",)


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("vive_timestamp.h", "timestamp_adapter.h"):
        copyfile(HERE / name, out / name)
    policy = HERE / "number.vive"
    embed_exports(out / "timestamp_adapter.h", native, runtime, "VIVE_FFMPEG_TIMESTAMP_LOCAL",
                  "vive_timestamp.h", [(policy, ("ff_timestamp_number",), (policy,))])
    source = HERE / "text.vive"
    return archive_exports(out, native, runtime, cc, "vive_timestamp.h", "libvive_timestamp.a",
                           [(source, ROOTS, (source,)),
                            (HERE / "trim.vive", ("ff_timestamp_trim",), ())])
