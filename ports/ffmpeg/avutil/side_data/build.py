"""Build the checked side-data array and its public static descriptor table."""
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports
from upstream.registration import checked_tables, c_string

HERE = Path(__file__).resolve().parent
ROOTS = ("sd_index", "sd_find", "sd_remove", "sd_free", "sd_append", "sd_new", "sd_add", "sd_clone")


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(HERE / "vive_side_data.h", link / "vive_side_data.h")
    rows = []
    for name, _, values in checked_tables(compiler, HERE / "descriptors.vive"):
        props, *label = values
        rows.append(f"    [AV_{name.upper()}] = {{ {c_string(label)}, {props} }},")
    (link / "frame_side_descriptors.h").write_text(
        "static const AVSideDataDescriptor vive_side_descriptors[] = {\n" + "\n".join(rows) + "\n};\n")
    source = HERE / "array.vive"
    return archive_exports(link, compiler, runtime, cc, "vive_side_data.h", "libvive_frame_side_data.a",
                           [(source, ROOTS, (source,))])
