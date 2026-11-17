"""Build the shared MPEG synthesis filter for Musepack, QDM2 and MPEG audio."""
from pathlib import Path
import shutil
import subprocess

from .scalar_order import scalar_dct_order

HERE = Path(__file__).resolve().parent
FIXED = ("mp3_dct32_fixed", "mpa_window_fixed")
SLOTS = ("mpa_synth_filter_fixed", "mpa_synth_filter_float")
HEADERS = {
    "adapter.h": "vive_mpa_synth_dsp.h",
    "dispatch.h": "vive_mpa_synth_dispatch.h",
    "dct.h": "vive_mpa_synth_dct.h",
}


def objects(out, native, cc, runtime, *, ffmpeg_source=None, emitted=None, flags=()):
    includes = out / "include"
    includes.mkdir(exist_ok=True, parents=True)
    order = scalar_dct_order(cc, ffmpeg_source)
    (includes / "vive_mpa_scalar_order.h").write_text(f"#define VIVE_MPA_SCALAR_DCT_PROFILE {order}\n")
    for source, dest in HEADERS.items():
        shutil.copyfile(HERE / source, includes / dest)
    generated = emitted or out / "synth_dsp"
    if not emitted:
        generated.mkdir(exist_ok=True)
        for path, roots, foreign in ((HERE.parent / "synthesis.vive", FIXED, False),
                                     (HERE / "slot.vive", SLOTS, True)):
            entries = [name for root in roots for name in (root, "vive_" + root)]
            grant = ["--trust-foreign-module", path] if foreign else []
            subprocess.run([native, "export-many", path, generated, *entries, *grant], check=True)
    products = []
    for root in (*FIXED, *SLOTS):
        obj = out / (root + ".o")
        subprocess.run([cc, "-std=c11", "-O3", "-fPIC", *flags, "-I", runtime,
                        "-c", generated / ("vive_" + root + ".c"), "-o", obj], check=True)
        products.append(obj)
    return products
