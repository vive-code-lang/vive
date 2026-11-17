"""Build the common Surface packet splitter under libavcodec."""
import argparse
import os
from pathlib import Path
import shutil
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("h26x_rbsp_capacity", "h26x_rbsp_refresh", "h26x_packet_split", "h26x_packet_close")


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    header = "vive_nal_packet.h"
    for name in (header, "rbsp_adapter.h", "nal_packet_adapter.h"):
        shutil.copyfile(HERE / name, link / name)
    packet = HERE / "packet.vive"
    storage = HERE / "storage.vive"
    return archive_exports(link, compiler, runtime, cc, header, "libvive_nal_packet.a", (
        (HERE / "capacity.vive", ROOTS[:1], ()),
        (storage, ROOTS[1:2], (storage,)),
        (packet, ROOTS[2:], (packet, storage)),
    ))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--core", type=Path, default=HERE.parents[3] / "core")
    parser.add_argument("--native-c", type=Path)
    parser.add_argument("--cc", default=os.environ.get("CC", "cc"))
    args = parser.parse_args()
    print(library(args.output.resolve(), args.native_c or args.core / ".lake/build/bin/nativeC",
                  args.cc, args.core / "runtime"))
