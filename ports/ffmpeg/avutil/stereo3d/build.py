"""Build the public stereo metadata API and its permanent native string storage."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports
from upstream.registration import checked_tables, c_string

HERE = Path(__file__).resolve().parent
ROOTS = ("stereo_name", "stereo_from_name", "stereo_defaults")


def catalog(native):
    tables = {name: bytes(values).split(b"\0")[:-1] for name, _, values in checked_tables(native, HERE / "names.vive")}
    names = bytearray(tables.pop("stereo_fallback")[0] + b"\0")
    offsets = {}
    lines = []
    for group, entries in tables.items():
        indices = bytearray()
        for label in entries:
            if label not in offsets:
                offsets[label] = len(names)
                names.extend(label + b"\0")
            indices.extend(offsets[label].to_bytes(4, "big"))
        lines.append(f"static const uint8_t {group}[] = {{ {', '.join(map(str, indices))} }};")
    lines.extend((f"static const char stereo_labels[] = {c_string(names)};",
                  f"enum {{ STEREO_LONGEST_NAME = {max(map(len, offsets))} }};"))
    return "\n".join(lines) + "\n"


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("vive_stereo3d.h", "stereo3d_adapter.h"):
        copyfile(HERE / name, out / name)
    (out / "stereo3d_catalog.h").write_text(catalog(native))
    return archive_exports(out, native, runtime, cc, "vive_stereo3d.h", "libvive_stereo3d.a",
                           [(HERE / "stereo.vive", ROOTS, ())])
