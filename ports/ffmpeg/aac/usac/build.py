"""Build native FFmpeg's checked USAC arithmetic and FAC/LPD parser workers."""
from pathlib import Path
import shutil
import subprocess
from avutil.local_exports import archive_exports
from aac.usac.reconstruction import build as reconstruction

HERE = Path(__file__).resolve().parent
AC = ("usac_ac_map", "usac_ac_context", "usac_ac_model", "usac_ac_update",
      "usac_ac_init", "usac_ac_decode", "usac_ac_finish")
LPD = ("usac_lpd_fac", "usac_lpd_header")
SPECTRAL = ("usac_spectral",)


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(HERE / "vive_usac.h", link / "vive_usac.h")
    reconstruction.headers(link)
    local = {"frame": ("usac_reset", "usac_frame"), "config": ("usac_config", "usac_escaped"), "core": ("usac_core",),
             "stereo": ("usac_stereo", "usac_group_window"), "mps_frame": ("usac_mps_frame",),
             "extension": ("usac_extension",)}
    for module, entries in local.items():
        source = HERE / (module + ".vive")
        symbols = [item for word in entries for item in (word, "vive_" + word)]
        with (link / ("vive_usac_" + module + "_local.h")).open("wb") as f:
            f.write(b'#include "vive_core.h"\n')
            subprocess.run([compiler, "export-local", "--host-prototypes", source, *symbols,
                            "--trust-foreign-module", source], stdout=f, check=True)
    for name in ("vive_core.h", "allocation.h"):
        shutil.copyfile(runtime / name, link / name)
    for part in ("ac", "lpd", "spectral", "frame", "config", "core", "stereo", "mps_frame", "extension"):
        name = "vive_usac_" + part + ".h"
        shutil.copyfile(HERE / name, link / name)
    groups = [(HERE / "arithmetic.vive", AC, ()), (HERE / "lpd.vive", LPD, ()),
              (HERE / "spectrum.vive", SPECTRAL, (HERE / "spectrum.vive",)), *reconstruction.groups()]
    return archive_exports(link, compiler, runtime, cc, "vive_usac.h", "libvive_usac.a", groups)
