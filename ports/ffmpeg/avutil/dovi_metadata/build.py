"""Build FFmpeg's public Dolby Vision record allocator and level lookup."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build
from h26x.hevc_parser.build import FLAGS

ROOTS = ("dovi_metadata_allocate", "dovi_metadata_level")


def library(out, native, cc, runtime, flags=()):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("vive_dovi_metadata.h", "dovi_metadata_adapter.h"):
        copyfile(HERE / name, out / name)
    source = HERE / "metadata.vive"
    return archive_exports(out, native, runtime, cc, "vive_dovi_metadata.h", "libvive_dovi_metadata.a",
                           [(source, ROOTS, (source,))], flags)


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    (args.out / args.mode / "fftools/resources").mkdir(parents=True, exist_ok=True)
    annexb_build.registered(args, HERE, FLAGS, standalone, version3=False)
