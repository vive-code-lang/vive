"""Build registered H.264, HEVC, and VVC coded-bitstream metadata callbacks."""
from pathlib import Path

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
AVC = ("h264_metadata_fragment", "h264_metadata_uuid")
HEVC = ("h265_metadata_fragment",)
VVC = ("h266_metadata_delimiter",)


def library(out, native, cc, runtime):
    avc = HERE / "h264.vive"
    hevc = HERE / "hevc.vive"
    vvc = HERE / "vvc.vive"
    return archive_exports(out, native, runtime, cc, "vive_h26x_metadata.h",
                           "libvive_h26x_metadata.a", [
                               (avc, AVC, (avc, HERE / "orientation.vive")),
                               (hevc, HEVC, (hevc,)), (vvc, VVC, (vvc,)),
                           ],
                           headers=HERE.glob("*.h"))
