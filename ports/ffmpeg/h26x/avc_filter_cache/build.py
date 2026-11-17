"""Build the checked H.264 macroblock filter cache."""
from pathlib import Path
from avutil.local_exports import NativeLibrary

HERE = Path(__file__).resolve().parent
ROOTS = ("avc_fill_cache", "avc_cache_inter")
GROUPS = tuple((HERE / name, (root,), (HERE / name,))
               for name, root in zip(("cache.vive", "motion.vive"), ROOTS))
PROVIDER = NativeLibrary(HERE, "vive_avc_filter_cache.h", "avc_filter_cache_adapter.h",
                         "VIVE_AVC_FILTER_CACHE_LOCAL", "libvive_avc_filter_cache.a", GROUPS)


def library(out, compiler, cc, runtime):
    return PROVIDER.build(out, runtime.parent, compiler, cc, local_exports=False)


if __name__ == "__main__":
    PROVIDER.main(__doc__)
