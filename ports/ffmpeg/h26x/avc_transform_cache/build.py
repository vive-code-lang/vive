"""Export the shared H.264 transform eligibility and coefficient history workers."""
from pathlib import Path
from avutil.local_exports import NativeLibrary

HERE = Path(__file__).resolve().parent
ROOTS = ("avc_record_coefficients", "avc_sub_transform")
PROVIDER = NativeLibrary(HERE, "vive_avc_transform_cache.h", "avc_transform_cache_adapter.h",
                         "VIVE_AVC_TRANSFORM_CACHE_LOCAL", "libvive_avc_transform_cache.a",
                         ((HERE / "coefficients.vive", ROOTS[:1], ()),
                          (HERE.parent / "partition_cache.vive", ROOTS[1:], ())))
if __name__ == "__main__":
    PROVIDER.main(__doc__)
