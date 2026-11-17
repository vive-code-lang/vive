"""Registered Atari AVR and Portable Voice Format PCM headers."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from . import Package


PORT = Path(__file__).resolve().parents[2]


def header_package(name, caller):
    roots = (name + "_probe", name + "_header")

    def library(out, native, cc, runtime):
        out.mkdir(parents=True, exist_ok=True)
        source = PORT / name / "header.vive"
        header = "vive_" + name
        for file in (header + ".h", header + "_adapter.h"):
            copyfile(source.parent / file, out / file)
        return archive_exports(out, native, runtime, cc, header + ".h", "lib" + header + ".a",
                               [(source, roots, (source,))])
    return Package(name, name + "/ffmpeg.patch", "libavformat/" + caller, roots, library,
                   ("--enable-demuxer=" + name,))


packages = (header_package("avr", "avr"), header_package("pvf", "pvfdec"))
