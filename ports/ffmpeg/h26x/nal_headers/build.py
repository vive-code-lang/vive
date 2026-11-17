"""Build the checked common H.264, HEVC, VVC and LCEVC NAL header reader."""
from pathlib import Path
from avutil.local_exports import NativeLibrary

HERE = Path(__file__).resolve().parent
LIB = NativeLibrary(HERE, "vive_nal_headers.h", "nal_headers_adapter.h",
                    "VIVE_NAL_HEADERS_LOCAL", "libvive_nal_headers.a",
                    ((HERE / "header.vive", ("h26x_header",), ()),))


if __name__ == "__main__":
    LIB.main(__doc__)
