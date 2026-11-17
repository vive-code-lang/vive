"""Build the registered FFmpeg ADTS AAC and LOAS demuxer callbacks."""
import argparse
import os
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ADTS = ("aacd_probe", "aacd_frame", "aacd_header", "aacd_packet")
LOAS = ("loas_probe", "loasd_header")


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    for header in HERE.glob("*.h"):
        copyfile(header, link / header.name)
    adts, loas = (HERE / (name + ".vive") for name in ("adts", "loas"))
    probe = HERE.parents[1] / "latm/read/read.vive"
    return archive_exports(link, compiler, runtime, cc, "vive_aac_containers.h", "libvive_aac_containers.a",
                           ((adts, ADTS, (adts,)), (probe, LOAS[:1], ()), (loas, LOAS[1:], (loas,))))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("output", type=Path)
    p.add_argument("--core", type=Path, default=HERE.parents[4] / "core")
    p.add_argument("--cc", default=os.environ.get("CC", "cc"))
    a = p.parse_args()
    print(library(a.output.resolve(), a.core / ".lake/build/bin/nativeC", a.cc, a.core / "runtime"))
