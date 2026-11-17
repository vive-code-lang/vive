"""Build the public configuration query and its two typed static slices."""
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports
from upstream.registration import checked_tables

HERE = Path(__file__).resolve().parent
ROOTS = ("ccfg_defaults", "ccfg_query")


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(HERE / "vive_codec_capabilities.h", link / "vive_codec_capabilities.h")
    (_, _, choices), = checked_tables(compiler, HERE / "choices.vive")
    image = ", ".join(map(str, choices))
    (link / "codec_capability_rows.h").write_text(
        f"static const enum AVColorRange ccfg_ranges[] = {{{image}}};\n"
        f"static const enum AVAlphaMode ccfg_alpha[] = {{{image}}};\n")
    source = HERE / "configuration.vive"
    return archive_exports(link, compiler, runtime, cc, "vive_codec_capabilities.h",
                           "libvive_codec_capabilities.a", [(source, ROOTS, (source,))])
