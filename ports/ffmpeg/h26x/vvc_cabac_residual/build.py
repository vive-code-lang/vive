"""Build the Surface VVC coefficient and transform CABAC syntax."""
import argparse
import os
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
SHARED = HERE.parent / "vvc_cabac"
ROOTS = ("vcr_geometry", "vcr_decode", "vcr_coded_flag", "vcr_quad_flag", "vcr_pos_flag", "vcr_skip_flag", "vcr_joint", "vcr_sbt", "vcr_horizontal", "vcr_lfnst", "vcr_mts", "vcr_end")


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    for source in (HERE / "vive_vvc_residual.h", HERE / "vvc_residual_adapter.h",
                   SHARED / "vvc_bin_abi.h", SHARED / "vvc_bin_adapter.h"):
        copyfile(source, link / source.name)
    return archive_exports(link, compiler, runtime, cc, "vive_vvc_residual.h", "libvive_vvc_residual.a", (
        (HERE / "state.vive", ROOTS[:1], ()),
        (HERE / "decode.vive", ROOTS[1:], (SHARED / "bins.vive",)),
    ))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("output", type=Path)
    p.add_argument("--core", type=Path, default=HERE.parents[3] / "core")
    p.add_argument("--cc", default=os.environ.get("CC", "cc"))
    a = p.parse_args()
    print(library(a.output.resolve(), a.core / ".lake/build/bin/nativeC", a.cc, a.core / "runtime"))
