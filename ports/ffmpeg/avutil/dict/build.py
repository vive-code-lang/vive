"""Build the complete Surface AVDictionary provider."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
MODULES = {
    "lookup": ("dict_key", "dict_count", "dict_iter", "dict_find"),
    "storage": ("dict_copy_bytes", "dict_set", "dict_clear", "dict_copy"),
    "integer": ("dict_integer",),
    "text": ("dict_text_parse", "dict_text_print"),
}
ROOTS = tuple(name for names in MODULES.values() for name in names)


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("dict_adapter.h", "vive_dict.h", "dict_text.h"):
        copyfile(HERE / name, out / name)
    grants = {"lookup": ("lookup",), "storage": ("lookup", "storage"), "text": ("text",)}
    return archive_exports(out, compiler, runtime, cc, "vive_dict.h", "libvive_dict.a", [
        (HERE / (module + ".vive"), roots, tuple(HERE / (m + ".vive") for m in grants.get(module, ())))
        for module, roots in MODULES.items()
    ])
