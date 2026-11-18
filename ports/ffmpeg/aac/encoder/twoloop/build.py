"""Build the AAC encoder two-loop search and native coefficient views."""
from pathlib import Path
from avutil.local_exports import NativeLibrary

HERE = Path(__file__).resolve().parent
WINDOWS = ("aac_twoloop_peak", "aac_twoloop_form")
RATES = ("aac_twoloop_rate", "aac_twoloop_measure")
ROOTS = (*WINDOWS, *RATES, "aac_twoloop_search")
GRANTS = tuple(HERE / (name + ".vive") for name in ("state", "thresholds", "quality", "pressure", "search", "budget"))
GRANTS += (HERE.parent / "psy/math.vive", HERE.parent / "bandwidth.vive")
GROUPS = ((HERE / "thresholds.vive", (*WINDOWS, "aac_twoloop_minsf"), GRANTS),
          (HERE / "budget.vive", RATES, GRANTS),
          (HERE / "search.vive", ("aac_twoloop_search",), GRANTS))

LIBRARY = NativeLibrary(HERE, "vive_aac_twoloop.h", "vive_aac_twoloop_adapter.h",
                        "VIVE_AAC_TWOLOOP_LOCAL", "libvive_aac_encoder_twoloop.a", GROUPS,
                        host_headers=("state_abi.h", "thresholds_abi.h", "search_abi.h"))


def library(link, native, cc, runtime, *, local_exports=False):
    return LIBRARY.build(link, runtime.parent, native, cc, local_exports=local_exports)
