"""Build the checked FFmpeg pixel catalog, negotiation and image-line functions."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from .catalog import catalog

HERE = Path(__file__).resolve().parent
MODULES = {
    "lookup": ("pd_ordinal", "pd_find", "pd_swap", "pd_enum_name", "pd_enum_find", "pd_chroma_pos", "pd_chroma_id"),
    "geometry": ("pd_geometry", "pd_known_geometry"),
    "negotiation": ("pd_loss", "pd_best"),
    "display": ("pd_display",),
    "lines": ("pd_line_plan", "pd_line_read", "pd_line_write"),
}
ROOTS = tuple(proc for module in MODULES.values() for proc in module)


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    for header in ("vive_pixdesc.h", "vive_lines.h"):
        copyfile(HERE / header, link / header)
    copyfile(HERE.parent / "overlap_view.h", link / "overlap_view.h")
    (link / "pix_catalog.h").write_text(catalog(compiler, HERE))
    groups = [(HERE / (name + ".vive"), (*roots, "pd_family") if name == "negotiation" else roots, ())
              for name, roots in MODULES.items()]
    return archive_exports(link, compiler, runtime, cc, "vive_pixdesc.h", "libvive_pixdesc.a", groups)
