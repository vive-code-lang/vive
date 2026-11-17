"""Build the checked AVC configuration reader and parameter-set retry encoder."""
from pathlib import Path
from avutil.local_exports import NativeLibrary

HERE = Path(__file__).resolve().parent
SOURCE = HERE / "extra.vive"
ROOTS = ("avc_extra", "avc_extra_escape")
PROVIDER = NativeLibrary(HERE, "vive_h264_extra.h", "avc_extra_adapter.h", "VIVE_H264_EXTRA_LOCAL",
                         "libvive_h264_extra.a", ((SOURCE, ROOTS, (SOURCE,)),))


def library(out, compiler, cc, runtime):
    return PROVIDER.build(out, runtime.parent, compiler, cc, local_exports=False)


if __name__ == "__main__":
    PROVIDER.main(__doc__)
