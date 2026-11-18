"""Build VVC context initialization, binarizations, filters and partitions."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
GROUPS = {
    "state": ("vcb_model", "vcb_init"),
    "bins": ("vcb_bypass", "vcb_bits", "vcb_truncated", "vcb_stream_egk", "vcb_stream_limited", "vcb_stream_bits"),
    "filter": ("vcb_sao_merge", "vcb_sao_type", "vcb_sao_abs", "vcb_alf_flag", "vcb_alf_aps", "vcb_alf_alt",
               "vcb_alf_index", "vcb_alf_cross", "vcb_act", "vcb_chroma_qp_flag", "vcb_tu_cb", "vcb_tu_cr",
               "vcb_tu_luma", "vcb_delta_qp", "vcb_chroma_qp_idx"),
    "partitions": ("vcb_neighbors", "vcb_inc", "vcb_split_flag", "vcb_split_mode", "vcb_non_inter"),
}
ROOTS = ("vcb_init", "vcb_bypass", "vcb_bits", *GROUPS["filter"], "vcb_neighbors", *GROUPS["partitions"][2:])


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    for name in ("vive_vvc_cabac.h", "vvc_syntax_adapter.h", "vvc_bin_abi.h", "vvc_bin_adapter.h"):
        copyfile(HERE / name, link / name)
    groups = []
    for name, roots in GROUPS.items():
        module = HERE / (name + ".vive")
        grants = (module,) if name in ("bins", "state") else (module, HERE / "bins.vive")
        groups.append((module, roots, grants))
    return archive_exports(link, compiler, runtime, cc, "vive_vvc_cabac.h", "libvive_vvc_cabac.a", groups)
