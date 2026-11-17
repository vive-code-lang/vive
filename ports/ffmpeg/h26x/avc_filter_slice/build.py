"""Build AVC slice deblocking and prediction-border preservation."""
from pathlib import Path
from avutil.local_exports import NativeLibrary

HERE = Path(__file__).resolve().parent
SOURCE = HERE / "schedule.vive"
ROOTS = ("avc_slice_filter", "avc_border", "avc_border_copy")
PROVIDER = NativeLibrary(HERE, "vive_avc_filter_slice.h", "avc_filter_slice_adapter.h",
                         "VIVE_AVC_FILTER_SLICE_LOCAL", "libvive_avc_filter_slice.a",
                         ((SOURCE, ROOTS, (SOURCE,)),))


def library(out, compiler, cc, runtime):
    return PROVIDER.build(out, runtime.parent, compiler, cc, local_exports=False)


if __name__ == "__main__":
    PROVIDER.main(__doc__)
