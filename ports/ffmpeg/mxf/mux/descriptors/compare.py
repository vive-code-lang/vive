"""Compare all registered MXF descriptor callbacks, including short and unseekable AVIO."""
import argparse
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2]))
from upstream.native_probe import relink
from upstream.packages.mxf_descriptors import package
from upstream.registered_client import overlay, registered_object


def run(build, install, directory):
    directory.mkdir(exist_ok=True)
    rel = Path(package.caller + ".c")
    source = overlay(build, directory, package) if install else (build / "src" / rel).resolve()
    flags = [f'-DVIVE_MXF_DESCRIPTOR_SOURCE="{source}"']
    if install:
        flags.extend(("-DCONFIG_LIBVIVE_MXF_DESCRIPTORS=1", "-I" + str(install)))
    obj = registered_object(build, rel, HERE / "compare.c", directory / "client.o", *flags)
    exe = directory / "probe"
    relink(build, obj, exe, [install / "libvive_mxf_descriptors.a"] if install else (), probe=True)
    return subprocess.check_output([exe])


def records(data):
    offset = 0
    while offset < len(data):
        rc, io, warnings, size = struct.unpack_from("=iiiI", data, offset)
        offset += 16
        yield rc, io, warnings, data[offset:offset + size]
        offset += size


def check(build, install):
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        stock = run(build, None, root / "stock")
        candidate = run(build, install, root / "candidate")
        cases = 0
        failures = 0
        bytes_written = 0
        for i, (left, right) in enumerate(zip(records(stock), records(candidate), strict=True)):
            if left != right:
                raise ValueError(f"descriptor case {i} differs: statuses {left[:3]}, {right[:3]}, "
                                 f"lengths {len(left[3])}, {len(right[3])}")
            failures += left[1] != 0
            bytes_written += len(left[3])
            cases += 1
    print(f"{cases} registered descriptors matched, including {failures} latched AVIO errors, "
          f"{bytes_written} output bytes")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("build", type=Path)
    p.add_argument("install", type=Path)
    a = p.parse_args()
    check(a.build.resolve(), a.install.resolve())
