"""Build the registered Matroska probe, recovery, cluster and packet readers."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
READ = ("mkv_stream_reset", "mkv_stream_resync", "mkv_stream_track", "mkv_stream_cluster",
        "mkv_stream_packet", "mkv_stream_close")
ROOTS = ("mkv_stream_probe", *READ)


def library(link, native, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    copyfile(HERE / "mkv_stream.h", link / "mkv_stream.h")
    reader = HERE / "read.vive"
    return archive_exports(link, native, runtime, cc, "mkv_stream.h", "libvive_mkv_stream.a",
                           ((HERE / "probe.vive", ("mkv_stream_probe",), ()), (reader, READ, (reader,))))
