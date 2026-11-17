"""NIST SPHERE probe and registered AVIO header reader."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from . import Package


HERE = Path(__file__).resolve().parents[2] / "nistsphere"


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("vive_nistsphere.h", "vive_nistsphere_adapter.h"):
        copyfile(HERE / name, out / name)
    header, reader = HERE / "header.vive", HERE / "reader.vive"
    return archive_exports(out, native, runtime, cc, "vive_nistsphere.h", "libvive_nistsphere.a",
                           [(header, ("nist_probe",), ()), (reader, ("nist_header",), (reader,))])


package = Package("nistsphere", "nistsphere/ffmpeg.patch", "libavformat/nistspheredec",
                  ("nist_probe", "nist_header"), library, ("--enable-demuxer=nistsphere",))
