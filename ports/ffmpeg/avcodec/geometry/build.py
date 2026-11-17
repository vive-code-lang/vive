"""Project checked codec/pixel-format geometry into FFmpeg's enum ABI."""
from collections import defaultdict
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports
from upstream.registration import checked_tables

HERE = Path(__file__).resolve().parent
ROOTS = ("cg_align", "cg_dimensions", "cg_sar", "cg_audio")


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(HERE / "vive_codec_geometry.h", link / "vive_codec_geometry.h")
    formats, codecs = [], defaultdict(list)
    for name, _, values in checked_tables(compiler, HERE / "formats.vive"):
        group, key = name.split("_", 1)
        if group == "format":
            formats.append(f"    [AV_PIX_FMT_{key.upper()}] = {values[0]},")
        elif group == "flags":
            codecs[key].append(f".flags = {values[0]}")
        else:
            codec = key.split("__")[0]
            family, x, y = values
            codecs[codec].append(f".blocks[{family}] = {(x << 4) | y}")
    rows = [f"    [AV_CODEC_ID_{id.upper()}] = {{ {', '.join(fields)} }}," for id, fields in codecs.items()]
    (link / "codec_geometry_rules.h").write_text(
        "static const uint8_t cg_formats[AV_PIX_FMT_NB] = {\n" + "\n".join(formats) + "\n};\n"
        "typedef struct CgCodec { uint8_t flags, blocks[9]; } CgCodec;\nstatic const CgCodec cg_codecs[] = {\n"
        + "\n".join(rows) + "\n};\n")
    source = HERE / "geometry.vive"
    return archive_exports(link, compiler, runtime, cc, "vive_codec_geometry.h", "libvive_codec_geometry.a",
                           [(source, ROOTS, (source,))])
