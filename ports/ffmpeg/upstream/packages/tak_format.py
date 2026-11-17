"""Raw TAK probe, metadata ownership and bounded packet reader."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from . import Package


HERE = Path(__file__).resolve().parents[2] / "tak/format"
ROOTS = ("tak_format_probe", "tak_format_header", "tak_format_packet")


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    copyfile(HERE / "tak_format_exports.h", out / "tak_format_exports.h")
    copyfile(HERE / "host.h", out / "vive_tak_format_host.h")
    source = HERE / "reader.vive"
    return archive_exports(out, native, runtime, cc, "tak_format_exports.h", "libvive_tak_format.a",
                           [(source, ROOTS, (source,))])


package = Package("tak-format", "tak/format/ffmpeg.patch", "libavformat/takdec", ROOTS, library,
                  ("--enable-demuxer=tak", "--enable-decoder=tak", "--enable-parser=tak"))
