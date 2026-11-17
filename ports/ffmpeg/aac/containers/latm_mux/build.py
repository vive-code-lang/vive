"""Build the LATM/LOAS muxer's Surface callbacks."""
import argparse
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("latm_mux_header", "latm_mux_packet", "latm_mux_filter")


def library(link, native, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    header = "vive_latm_mux.h"
    for name in (header, "latm_mux_adapter.h"):
        copyfile(HERE / name, link / name)
    source = HERE / "mux.vive"
    return archive_exports(link, native, runtime, cc, header, "libvive_latm_mux.a",
                           ((source, ROOTS, (source,)),))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--core", type=Path, default=HERE.parents[4] / "core")
    parser.add_argument("--cc", default="cc")
    args = parser.parse_args()
    print(library(args.output, args.core / ".lake/build/bin/nativeC", args.cc, args.core / "runtime"))
