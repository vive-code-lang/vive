"""Build the shared AVC, HEVC and VVC coded-bitstream configuration reader."""
import argparse
import os
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("cbs_cfg_record", "cbs_cfg_split")


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    header = "vive_h26x_configuration.h"
    for name in (header, "cbs_configuration_call.h", "cbs_configuration_adapter.h"):
        copyfile(HERE / name, link / name)
    source = HERE / "records.vive"
    return archive_exports(link, compiler, runtime, cc, header, "libvive_h26x_configuration.a",
                           ((source, ROOTS, (source,)),))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("output", type=Path)
    p.add_argument("--core", type=Path, default=HERE.parents[3] / "core")
    p.add_argument("--cc", default=os.environ.get("CC", "cc"))
    a = p.parse_args()
    print(library(a.output.resolve(), a.core / ".lake/build/bin/nativeC", a.cc, a.core / "runtime"))
