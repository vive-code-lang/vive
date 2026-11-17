from pathlib import Path
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("tx_plan_request", "tx_plan_required", "tx_plan_candidate")


def library(link, compiler, cc, runtime):
    return archive_exports(link, compiler, runtime, cc, HERE / "tx_plan_vive.h", "libvive_tx_plan.a",
                           ((HERE / "plan.vive", ROOTS, ()),))
