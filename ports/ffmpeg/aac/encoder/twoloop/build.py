"""Build the AAC two-loop search in the caller that owns its band layout."""
from pathlib import Path

from avutil.local_exports import NativeLibrary

HERE = Path(__file__).resolve().parent
THRESHOLDS = HERE / "thresholds.vive"
SEARCH = HERE / "search.vive"
WINDOW_GRANTS = (THRESHOLDS, HERE.parent / "psy/math.vive")
GRANTS = (*WINDOW_GRANTS, SEARCH, HERE / "state.vive", HERE / "pressure.vive",
          HERE / "quality.vive", HERE.parent / "bandwidth.vive")
GROUPS = ((THRESHOLDS, ("aac_twoloop_peak", "aac_twoloop_form"), WINDOW_GRANTS),
          (SEARCH, ("aac_twoloop_search",), GRANTS))
ROOTS = tuple(name for _, names, _ in GROUPS for name in names)

LIBRARY = NativeLibrary(
    HERE, "vive_aac_twoloop.h", "vive_aac_twoloop_adapter.h",
    "VIVE_AAC_TWOLOOP_LOCAL", "libvive_aac_encoder_twoloop.a", GROUPS,
    host_headers=("state_abi.h", "thresholds_abi.h", "search_abi.h"),
    c_hosts={SEARCH: HERE / "bands.host"}, generated_header=True,
)


def library(link, native, cc, runtime, *, local_exports=True):
    return LIBRARY.build(link, runtime.parent, native, cc, local_exports=local_exports)
