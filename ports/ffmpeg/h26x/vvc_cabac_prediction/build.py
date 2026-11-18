"""Build the checked VVC prediction and palette CABAC syntax."""
import argparse
import os
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
COMMON = HERE.parent / "vvc_cabac"
NAMES = """
pred_mode_plt_flag intra_bdpcm_luma_flag intra_bdpcm_luma_dir_flag intra_bdpcm_chroma_flag
intra_bdpcm_chroma_dir_flag intra_subpartitions_mode_flag intra_luma_mpm_flag cclm_mode_flag
palette_transpose_flag copy_above_palette_indices_flag general_merge_flag mmvd_merge_flag
mmvd_cand_flag ciip_flag cu_affine_type_flag sym_mvd_flag abs_mvd_greater0_flag
abs_mvd_greater1_flag mvp_lx_flag bypass_flag pred_mode_flag pred_mode_ibc_flag cu_skip_flag
intra_mip_flag intra_mip_mode intra_luma_ref_idx isp_split_type intra_luma_not_planar_flag
intra_luma_mpm_idx intra_luma_mpm_remainder cclm_mode_idx intra_chroma_pred_mode palette_count
new_palette_entries run_copy_flag palette_idx_idc palette_escape_val merge_subblock_flag
inter_affine_flag merge_subblock_idx regular_merge_flag mmvd_offset_coding merge_idx
merge_gpm_partition_idx merge_gpm_idx pred_flag ref_idx_lx abs_mvd_minus2 amvr_shift bcw_idx
""".split()
ROOTS = tuple("vcp_" + n for n in NAMES)


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    header = "vive_vvc_cabac_prediction.h"
    for path in (HERE / header, HERE / "vvc_prediction_adapter.h", COMMON / "vvc_bin_adapter.h", COMMON / "vvc_bin_abi.h"):
        copyfile(path, out / path.name)
    src = HERE / "prediction.vive"
    return archive_exports(out, compiler, runtime, cc, header, "libvive_vvc_cabac_prediction.a",
                           ((src, ("vcp_mip_maximum", *ROOTS), (src, COMMON / "bins.vive")),))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    parser.add_argument("--core", type=Path, default=HERE.parents[3] / "core")
    parser.add_argument("--cc", default=os.environ.get("CC", "cc"))
    a = parser.parse_args()
    print(library(a.out.resolve(), a.core / ".lake/build/bin/nativeC", a.cc, a.core / "runtime"))
