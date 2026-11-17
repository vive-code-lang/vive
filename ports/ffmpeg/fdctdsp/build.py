"""Build the checked forward-DCT kernels and FFmpeg's function-table adapter."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports


HERE = Path(__file__).resolve().parent
MODULES = {
    "dispatch.vive": "fdct_selection",
    "integer.vive": "fdct_integer",
    "faan.vive": "fdct_faan",
    "sse2.vive": "fdct_sse2",
    "neon.vive": "fdct_neon",
    "altivec.vive": "fdct_altivec",
}


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in ("fdct_vive.h", "fdct_vive_adapter.h", "fdct_faan_adapter.h", "altivec_call.h"):
        copyfile(HERE / header, out / header)
    std = runtime.parent / "std"
    grants = {"faan.vive": (HERE / "faan.vive", std / "ambient_f32.vive", std / "ambient_f64.vive"),
              "altivec.vive": (HERE / "altivec.vive",)}
    groups = [(HERE / module, (procedure,), grants.get(module, ())) for module, procedure in MODULES.items()]
    return archive_exports(out, compiler, runtime, cc, "fdct_vive.h", "libvive_fdctdsp.a", groups)
