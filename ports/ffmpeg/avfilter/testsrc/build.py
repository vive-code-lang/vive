"""Build the registered allrgb source and the allyuv pixel row."""
from pathlib import Path
import shutil
import json
import subprocess

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent


def library(out, native, cc, runtime):
    include = out / "include"
    include.mkdir(parents=True, exist_ok=True)
    for header in ("vive_testsrc.h", "allrgb_adapter.h"):
        shutil.copyfile(HERE / header, include / header)
    bits = json.loads(subprocess.check_output([native, "reference", HERE / "descriptor.vive", "allrgb_pixel_format"]))["result"]
    name = bits.to_bytes(8, "big").lstrip(b"\0").decode("ascii")
    (include / "vive_allrgb_format.h").write_text(f"#define VIVE_ALLRGB_PIXEL_FORMAT AV_PIX_FMT_{name}\n")
    return archive_exports(out, native, runtime, cc, "include/vive_testsrc.h", "libvive_testsrc_colors.a",
                           [(HERE / "rows.vive", ("allrgb_row", "allyuv_row"), ()),
                            (HERE / "allrgb.vive", ("allrgb_init", "allrgb_config", "allrgb_activate",
                                                   "allrgb_paint", "allrgb_uninit"), (HERE / "allrgb.vive",))])
