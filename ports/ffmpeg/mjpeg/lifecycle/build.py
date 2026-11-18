"""Checked lifetime and Huffman materialization for the registered MJPEG family."""
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports
from upstream.registration import checked_tables

HERE = Path(__file__).resolve().parent
LIFETIME = tuple(f"mjpeg_life_{name}" for name in ("defaults", "init", "close", "flush"))
HUFFMAN = tuple(f"mjpeg_life_{name}" for name in ("code_lengths", "vlc_symbols"))
ROOTS = (*LIFETIME, "mjpeg_life_store_table")


def library(link, compiler, cc, runtime):
    link.mkdir(exist_ok=True, parents=True)
    for header in ("jpeg_life_vive.h", "jpeg_life_tables.h", "jpeg_life_init.h",
                   "jpeg_life_end.h", "jpeg_life_vlc.h"):
        shutil.copyfile(HERE / header, link / header)
    tables = checked_tables(compiler, HERE.parent / "default_huffman.vive")
    with (link / "jpeg_life_data.h").open("w") as out:
        out.write("/* T.81 Annex K tables from default_huffman.vive. */\n")
        for name, _, values in tables:
            data = ", ".join(map(str, (0, *values)))
            out.write(f"static const uint8_t {name}[] = {{{data}}};\n")
        out.write("static const struct { const uint8_t *data; size_t size; } jpeg_defaults[] = {\n")
        for kind in ("dc", "ac"):
            for chroma in ("luma", "chroma"):
                name = f"jpeg_std_{kind}_{chroma}"
                out.write(f"    {{ {name}, sizeof({name}) - 1 }},\n")
        out.write("};\n")
    with (link / "jpeg_life_resources.h").open("w") as out:
        out.write("enum ViveJPEGRelease {\n")
        for name, _, values in checked_tables(compiler, HERE / "resources.vive"):
            out.write(f"    {name.upper()} = {values[0]},\n")
        out.write("};\n")
    control = HERE / "lifecycle.vive"
    groups = ((control, LIFETIME, (control,)),
              (HERE / "huffman.vive", (*HUFFMAN, "mjpeg_life_store_table"), ()))
    return archive_exports(link, compiler, runtime, cc, "jpeg_life_vive.h",
                           "libvive_mjpeg_lifecycle.a", groups)
