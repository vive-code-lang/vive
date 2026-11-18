from pathlib import Path
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
POLICY = ("tx_plan_request", "tx_plan_required", "tx_plan_candidate")
ORDER = ("tx_plan_order",)
LIFETIME = ("tx_context_reset", "tx_identity_supported", "tx_identity_copy")
EXECUTION = ("tx_plan_execute",)
MAPS = ("tx_map_identity_or_reverse", "tx_map_invert")
CATALOG = ("tx_plan_collect", "tx_plan_decompose")
ROOTS = POLICY + ORDER + LIFETIME + EXECUTION + CATALOG


def library(link, compiler, cc, runtime):
    lifetime = HERE / "lifecycle.vive"
    execution = HERE / "execution.vive"
    catalog = HERE / "catalog.vive"
    groups = ((HERE / "plan.vive", POLICY, ()),
              (HERE / "order.vive", ORDER, ()),
              (lifetime, LIFETIME, (lifetime,)),
              (execution, EXECUTION, (execution,)),
              (catalog, CATALOG, (catalog,)),
              (HERE.parent / "tx_maps/maps.vive", MAPS, ()))
    return archive_exports(link, compiler, runtime, cc, HERE / "tx_plan_vive.h",
                           "libvive_tx_plan.a", groups)
