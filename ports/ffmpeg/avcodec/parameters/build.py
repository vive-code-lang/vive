"""Build checked codec parameter transfer and its bidirectional C ABI field map."""
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports
from upstream.registration import checked_tables

HERE = Path(__file__).resolve().parent
ROOTS = ("codecpar_alloc", "codecpar_free", "codecpar_transfer", "codecpar_bytes")


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(HERE / "vive_codecpar.h", link / "vive_codecpar.h")
    groups = ["COMMON", "GEOMETRY", "VIDEO", "SAMPLE_FORMAT", "AUDIO"]
    rows = {name: [] for name in [*groups, "DEFAULTS"]}
    for name, _, values in checked_tables(compiler, HERE / "fields.vive"):
        form, fields = name.split("_", 1)
        parameter, context = fields.split("__")
        if form == "map":
            rows[groups[values[0]]].append((parameter, context))
        else:
            literal = {"none": "-1", "rational": "((AVRational){0, 1})"}.get(context, context.upper())
            rows["DEFAULTS"].append((parameter, literal))
    (link / "codecpar_fields.h").write_text("".join(
        f"#define CP_{name}(F) " + " ".join(f"F({a}, {b})" for a, b in fields) + "\n"
        for name, fields in rows.items()))
    source = HERE / "parameters.vive"
    return archive_exports(link, compiler, runtime, cc, "vive_codecpar.h", "libvive_codecpar.a",
                           [(source, ROOTS, (source,))])
