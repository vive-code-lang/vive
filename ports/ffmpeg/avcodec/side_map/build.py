"""Bind side-data enum pairs and expose the conversion workers."""
from pathlib import Path
import shutil
from avutil.local_exports import archive_exports
from upstream.registration import checked_tables

HERE = Path(__file__).resolve().parent
ROOTS = ("csm_image", "csm_convert")


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(HERE / "vive_codec_side_map.h", link / "vive_codec_side_map.h")
    rows = []
    for name, _, values in checked_tables(compiler, HERE / "types.vive"):
        packet, frame = name.removeprefix("csm_pkt_").upper().split("__FRM_")
        rows.append((values[0], f"    {{AV_PKT_DATA_{packet}, AV_FRAME_DATA_{frame}}},"))
    entries = "\n".join(row for _, row in sorted(rows))
    (link / "codec_side_map_rows.h").write_text(
        f"{entries}\n    {{ AV_PKT_DATA_NB }}\n")
    source = HERE / "conversion.vive"
    return archive_exports(link, compiler, runtime, cc, "vive_codec_side_map.h", "libvive_codec_side_map.a",
                           [(source, ROOTS, (source,))])
