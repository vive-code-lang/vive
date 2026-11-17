"""Public FFmpeg packet encryption information and key-system initialization data."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from . import Package

HERE = Path(__file__).resolve().parents[2] / "avutil/encryption_info"
OBJECTS = tuple("enc_" + name for name in (
    "packet_new", "packet_drop", "clone", "packet_size", "packet_read", "packet_write",
    "init_new", "init_drop", "init_size", "init_read", "init_write",
))
WIRE = ("enc_copy_bytes", "enc_subsamples")
GROUPS = ((HERE / "objects.vive", OBJECTS, (HERE / "objects.vive",)), (HERE / "wire.vive", WIRE, ()))


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("vive_encryption.h", "encryption_adapter.h"):
        copyfile(HERE / name, out / name)
    return archive_exports(out, compiler, runtime, cc, "vive_encryption.h", "libvive_encryption.a", GROUPS)


package = Package("encryption", "avutil/encryption_info/ffmpeg.patch", "libavutil/encryption_info",
                  OBJECTS + WIRE, library, ())
