"""Install shared ID3 header, extra record and writer providers."""
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports
from .extras.build import ENTRIES as EXTRAS
from .write.build import ENTRIES as WRITER

HERE = Path(__file__).resolve().parent
HEADER = ("id3_header_match", "id3_header_length")
V1 = ("id3v1_read",)


def library(out, native, cc, runtime):
    out.mkdir(exist_ok=True, parents=True)
    for source, target in (("header_api.h", "vive_id3_header_api.h"), ("v1_api.h", "vive_id3v1_api.h"),
                           ("extras/host.h", "vive_id3_extra.h"), ("extras/adapter.h", "vive_id3_extra_adapter.h"),
                           ("write/api.h", "vive_id3_writer.h"), ("write/adapter.h", "vive_id3_writer_adapter.h")):
        shutil.copyfile(HERE / source, out / target)
    workers = (("header", HEADER), ("v1", V1), ("extras/records", EXTRAS), ("write/writer", WRITER))
    groups = []
    for name, roots in workers:
        source = HERE / (name + ".vive")
        groups.append((source, roots, (source,)))
    return archive_exports(out, native, runtime, cc, "vive_id3.h", "libvive_id3.a", groups, generated_header=True)
