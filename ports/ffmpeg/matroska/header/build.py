"""Build the registered Matroska document header, attachment and chapter reader."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
FORMAT = ("mkv_header_read", "mkv_header_doc_type")
METADATA = ("mkv_header_matches", "mkv_header_copy_bytes", "mkv_header_attachments", "mkv_header_chapters")
ROOTS = (*FORMAT, *METADATA)


def library(link, native, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    copyfile(HERE / "mkv_header.h", link / "mkv_header.h")
    fmt, metadata = HERE / "format.vive", HERE / "metadata.vive"
    std = HERE.parents[3] / "core/std"
    machine = std / "native/float_to_int.vive"
    groups = ((fmt, FORMAT, (fmt, std / "ambient_f64.vive", machine)), (metadata, METADATA, (metadata,)))
    return archive_exports(link, native, runtime, cc, "mkv_header.h", "libvive_mkv_header.a",
                           groups, ("-fno-fast-math", "-frounding-math", "-ffp-contract=off"),
                           asm_modules={fmt: (machine,)})
