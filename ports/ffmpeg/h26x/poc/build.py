"""Compile the H.264 parser and decoder's shared picture-order and profile workers."""
from pathlib import Path
from avutil.local_exports import NativeLibrary

HERE = Path(__file__).resolve().parent
ROOTS = ("h264_poc", "h264_profile")
PROVIDER = NativeLibrary(HERE, "vive_h264_poc.h", "avc_poc_adapter.h", "VIVE_H264_POC_LOCAL",
                         "libvive_h264_poc.a", ((HERE / "order.vive", ROOTS, ()),))


def library(out, compiler, cc, runtime):
    return PROVIDER.build(out, runtime.parent, compiler, cc, local_exports=False)


if __name__ == "__main__":
    PROVIDER.main(__doc__)
