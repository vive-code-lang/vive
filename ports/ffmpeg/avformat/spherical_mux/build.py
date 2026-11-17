"""Build the spherical video writers at the MOV and Matroska muxer callbacks."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
MOV = ("mov_mux_sv3d", "mov_mux_projection_tag", "mov_mux_vexu")
MKV = ("mkv_mux_projection",)


def library(out, native, cc, runtime):
    include = out / "sphere_mux"
    include.mkdir(parents=True, exist_ok=True)
    copyfile(HERE / "vive_sphere_mux.h", out / "vive_sphere_mux.h")
    for name in ("mov_adapter.h", "mkv_adapter.h"):
        copyfile(HERE / name, include / name)
    mov, mkv = HERE / "mov.vive", HERE / "matroska.vive"
    return archive_exports(out, native, runtime, cc, "vive_sphere_mux.h", "libvive_sphere_mux.a",
                           [(mov, MOV, (mov,)), (mkv, MKV, (mkv, runtime.parent / "std/ambient_f64.vive"))])
