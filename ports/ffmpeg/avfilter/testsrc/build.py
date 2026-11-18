"""Build the checked video source scheduler and color row workers."""
from pathlib import Path
import shutil
import json
import subprocess

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent


def library(out, native, cc, runtime):
    include = out / "include"
    include.mkdir(parents=True, exist_ok=True)
    for header in ("vive_testsrc.h", "allrgb_adapter.h", "source_io.h"):
        shutil.copyfile(HERE / header, include / header)
    bits = json.loads(subprocess.check_output([native, "reference", HERE / "descriptor.vive", "allrgb_pixel_format"]))["result"]
    name = bits.to_bytes(8, "big").lstrip(b"\0").decode("ascii")
    (include / "vive_allrgb_format.h").write_text(f"#define VIVE_ALLRGB_PIXEL_FORMAT AV_PIX_FMT_{name}\n")
    roots = {
        "rows": ("allrgb_row", "allyuv_row"),
        "allrgb": ("allrgb_init", "allrgb_config", "allrgb_paint"),
        "patterns": ("hald_side", "hald_paint", "hald_samples", "chart_dimensions", "chart_paint",
                     "spectrum_row", "spectrum_paint"),
        "zoneplate": ("zone_lut", "zone_slice", "zone_samples"),
        "ramps": ("ramp_line", "ramp_paint"),
        "motion": ("motion_noise", "motion_paint"),
        "classic": ("classic_paint", "classic_row"),
        "bars": ("bars_paint", "bar_fill"),
        "source": ("testsrc_activate", "testsrc_uninit"),
    }
    groups = []
    for module, names in roots.items():
        source = HERE / (module + ".vive")
        groups.append((source, names, () if module == "rows" else (source,)))
    return archive_exports(out, native, runtime, cc, "include/vive_testsrc.h", "libvive_testsrc_colors.a", groups)
