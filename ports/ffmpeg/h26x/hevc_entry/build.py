"""Build FFmpeg HEVC slice admission, entry points and coding-tree-block workers."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build
from h26x.hevc_parser.build import FLAGS

MODULES = {
    "offsets.vive": ("hevc_entry_header", "hevc_entry_offsets"),
    "scheduling.vive": ("hevc_run_slice_segments",),
    "row.vive": ("hevc_decode_row",),
}
ROOTS = tuple(root for group in MODULES.values() for root in group)


def library(out, native, cc, runtime, flags=()):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("vive_hevc_entry.h", "header_adapter.h", "row_adapter.h", "entry_adapter.h"):
        copyfile(HERE / name, out / name)
    copyfile(HERE.parent / "bit_context.h", out / "h26x_bit_context.h")
    groups = [(HERE / file, names, (HERE / file,)) for file, names in MODULES.items()]
    return archive_exports(out, native, runtime, cc, "vive_hevc_entry.h", "libvive_hevc_entry.a",
                           groups, flags)


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, standalone, version3=False)
