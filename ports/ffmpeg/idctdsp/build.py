"""Build checked inverse-DCT functions and the IDCTDSP callback adapter."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports
from upstream.registration import checked_tables

HERE = Path(__file__).resolve().parent
LAYOUT = ("idct_scan", "idct_permutation", "idct_pixels")
MODULES = {"simple.vive": "idct_simple", "reference.vive": "idct_ref_image",
           "faan.vive": "idct_faan_transform", "xvid.vive": "idct_xvid_transform",
           "altivec.vive": "idct_ppc_transform"}
ROOTS = ("idct_select", *LAYOUT, *MODULES.values())


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    for name in ("idct_vive.h", "idct_vive_adapter.h"):
        copyfile(HERE / name, link / name)
    with (link / "idct_families.h").open("w") as out:
        for name, file in (("ViveIDCTFamily","families.vive"), ("ViveIDCTCPU","targets.vive")):
            out.write(f"enum {name} {{\n")
            for key, _, value in checked_tables(compiler, HERE / file):
                out.write(f"    {key.upper()} = {value[0]},\n")
            out.write("};\n")
    std = runtime.parent / "std"
    faan = HERE / "faan.vive"
    groups = [(HERE / "layout.vive", LAYOUT, ()), (HERE / "dispatch.vive", ("idct_select",), ())]
    for file, name in MODULES.items():
        grants = (faan, std / "ambient_f32.vive", std / "ambient_f64.vive") if file == "faan.vive" else ()
        groups.append((HERE / file, (name,), grants))
    return archive_exports(link, compiler, runtime, cc, "idct_vive.h", "libvive_idctdsp.a", groups)
