"""Build the checked Matroska element readers and their borrowed AVIO adapters."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ELEMENTS = ("mkv_element_number", "mkv_scalar", "mkv_master", "mkv_string", "mkv_text_bytes",
            "mkv_binary", "mkv_binary_bytes")
ROOTS = ("mkv_read_number", *ELEMENTS)


def library(link, native, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    copyfile(HERE / "mkv_ebml.h", link / "mkv_ebml.h")
    io, reader, elements = (HERE / name for name in ("io.vive", "input.vive", "elements.vive"))
    groups = ((HERE.parent / "ebml.vive", ("mkv_vint_prefix",), ()),
              (reader, ("mkv_read_number",), (io, reader)),
              (elements, ELEMENTS, (io, reader, elements)))
    return archive_exports(link, native, runtime, cc, "mkv_ebml.h", "libvive_mkv_ebml.a", groups,
                           ("-fno-fast-math", "-frounding-math", "-ffp-contract=off"),
                           procedures={"mkv_vint_prefix": "ebml_prefix"})
