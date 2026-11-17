"""Build HEVC stream metadata and software/hardware pixel-format negotiation."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build
from h26x.hevc_parser.build import FLAGS

FORMATS = ("hevc_format_order", "hevc_alpha_video", "hevc_export_views", "hevc_select_format")
METADATA = ("hevc_export_stream", "hevc_export_stream_sei")
ROOTS = FORMATS + METADATA


def library(out, native, cc, runtime, flags=()):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("vive_hevc_formats.h", "hevc_formats_adapter.h", "hevc_stream_metadata.h"):
        copyfile(HERE / name, out / name)
    form, meta = HERE / "formats.vive", HERE / "metadata.vive"
    return archive_exports(out, native, runtime, cc, "vive_hevc_formats.h", "libvive_hevc_formats.a",
                           [(form, FORMATS, (form,)), (meta, METADATA, (meta,))], flags)


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, standalone, version3=False)
