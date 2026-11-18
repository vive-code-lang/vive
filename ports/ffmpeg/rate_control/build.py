"""Rate control shared by FFmpeg's native MPEG video encoders."""
from pathlib import Path

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ENTRIES = {
    "estimate": ("rc_estimate",),
    "stats": ("rc_stats_write",),
    "adaptive": ("rc_adaptive",),
    "plans": ("rc_plan_read_stats", "rc_plan_pass2", "rc_plan_open", "rc_plan_close"),
    "equation": ("rc_equation", "rc_quant_ratio"),
    "quantizer": tuple("mpeg_rc_"+s for s in ("fps_q","fps","quant_limits","limit_delta","modify_quant","vbv_update")),
}
ROOTS = tuple(r for group in ENTRIES.values() for r in group)


def library(out, native, cc, runtime):
    grants = tuple(HERE / (s + ".vive") for s in (*ENTRIES, "numbers"))
    ambient = tuple(runtime.parent / "std" / f"ambient_f{bits}.vive" for bits in (32,64))
    groups = [(HERE / (name + ".vive"), roots, (*grants, *ambient)) for name, roots in ENTRIES.items()]
    return archive_exports(out,native,runtime,cc,"vive_rate_control.h","libvive_rate_control.a",groups,
                           headers=tuple(HERE.glob("*_adapter.h")),generated_header=True)
