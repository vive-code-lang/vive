"""Build the shared checked PCM read, packet sizing and seek operations."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
PCM = ("pcm_packet_size", "pcm_seek_position", "pcm_raw_read")
AIFF = ("aiff_packet_request", "aiff_packet_finish")


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    copyfile(HERE / "pcm_format_vive.h", out / "pcm_format_vive.h")
    port = HERE.parents[1]
    return archive_exports(out, native, runtime, cc, "pcm_format_vive.h", "libvive_pcm_format.a",
                           [(HERE / "packet.vive", PCM[:2], ()),
                            (HERE / "read.vive", PCM[2:], (port / "avformat/packet/read.vive",)),
                            (port / "aiff/packet.vive", AIFF, ())], flags=("-O3",))
