"""Build the native JPEG 2000 decoder's frame, tile and header workers."""
from pathlib import Path

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
MARK = HERE.parent / "markers"
CALLERS = (
    (MARK / "size.vive", ("j2km_siz",), ()),
    (MARK / "coding.vive", ("j2km_cap", "j2km_roi", "j2km_coding", "j2km_quantization"), ()),
    (MARK / "segments.vive", ("j2km_poc", "j2km_sot"), ()),
    (HERE / "frame.vive", ("j2kd_init", "j2kd_frame"), (HERE / "layout.vive", MARK / "boxes.vive", MARK / "headers.vive")),
    (HERE / "output.vive", ("j2kd_tile", "j2kd_pixels"), (HERE / "blocks.vive",)),
)
ROOTS = tuple(name for _, group, _ in CALLERS for name in group)
MCT = ("j2kd_mct",)


def library(out, native, cc, runtime):
    groups = [(source, entries, (source, *imports)) for source, entries, imports in CALLERS]
    mct = HERE / "mct.vive"
    groups.append((mct, MCT, (mct,)))
    headers = (HERE / "j2k_decoder_adapter.h", HERE / "j2k_mct_adapter.h", HERE.parents[1] / "avutil/plane_span.h",
               MARK / "j2k_marker_adapter.h", MARK / "size_adapter.h", MARK / "coding_adapter.h")
    return archive_exports(out, native, runtime, cc, "vive_j2k_decoder.h", "libvive_j2k_decoder.a",
                           groups, headers=headers, generated_header=True)
