from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from . import Package

HERE = Path(__file__).resolve().parents[2] / "avfilter/negotiation"
ROOTS = (
    "neg_merge_numbers",
    "neg_merge_layouts",
    "neg_check_numbers",
    "neg_check_layouts",
    "neg_print",
    "neg_mergers",
)


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in ("vive_filter_negotiation.h", "format_negotiation_host.h"):
        copyfile(HERE / header, out / header)
    source = HERE / "merge.vive"
    return archive_exports(out, native, runtime, cc, "vive_filter_negotiation.h", "libvive_filter_negotiation.a",
                           ((source, ROOTS, (source,)),))


package = Package("filter-negotiation", "avfilter/negotiation/ffmpeg.patch", "libavfilter/formats", ROOTS, library)
