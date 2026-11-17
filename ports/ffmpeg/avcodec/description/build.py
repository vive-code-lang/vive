"""Bind checked format fragments to the typed arguments of av_bprintf."""
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports
from upstream.registration import checked_tables, c_string

HERE = Path(__file__).resolve().parent
ROOTS = ("cd_describe",)


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(HERE / "vive_codec_description.h", link / "vive_codec_description.h")
    casts = {"s": "(const char *)(uintptr_t)", "i": "(int)", "u": "(unsigned)", "l": "(long long)(int64_t)"}
    functions = []
    for symbol, _, image in checked_tables(compiler, HERE / "text.vive"):
        literal = c_string(image)
        if symbol.startswith("literal_"):
            name = symbol.removeprefix("literal_")
            functions.append(f"bool ff_vive_cd_word_{name}(uint64_t *out) {{ *out = CD_WORD({literal}); return true; }}")
            continue
        name, signature = symbol.removeprefix("fmt_").split("__")
        parameters = list(enumerate(signature.removesuffix("z")))
        arguments = "".join(f", uint64_t arg{i}" for i, _ in parameters)
        values = "".join(f", {casts[kind]}arg{i}" for i, kind in parameters)
        functions += [f"bool ff_vive_cd_put_{name}(uint64_t job{arguments})",
                      f"{{ av_bprintf(&CD_JOB(job)->print, {literal}{values}); return true; }}"]
    (link / "codec_description_text.h").write_text("\n".join(functions) + "\n")
    source = HERE / "description.vive"
    return archive_exports(link, compiler, runtime, cc, "vive_codec_description.h", "libvive_codec_description.a",
                           [(source, ROOTS, (source,))])
