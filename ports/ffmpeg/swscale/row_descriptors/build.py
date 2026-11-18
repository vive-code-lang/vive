"""Compile horizontal and vertical filter-descriptor execution."""
from pathlib import Path

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
HORIZONTAL = ("swd_h_init", "swd_h_rows")
VERTICAL = ("swd_v_init", "swd_v_bind", "swd_v_rows")


def library(out, native, cc, runtime):
    return archive_exports(out, native, runtime, cc, "vive_sws_rows.h", "libvive_sws_rows.a",
                           [(HERE / "horizontal.vive", HORIZONTAL, (HERE / "horizontal.vive",)),
                            (HERE / "vertical.vive", VERTICAL, (HERE / "vertical.vive",))],
                           headers=(HERE / name for name in ("vive_sws_rows.h", "swscale_row_host.h", "swscale_h_rows.h", "swscale_v_rows.h")))
