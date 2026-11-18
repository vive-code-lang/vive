from pathlib import Path

from avutil.local_exports import archive_exports
from . import Package

HERE = Path(__file__).resolve().parents[2] / "avformat/adaptive/hls_sample"
ROOTS = ("hls_sample_setup", "hls_sample_stream", "hls_sample_packet")


def library(out, native, cc, runtime):
    module = HERE / "sample.vive"
    return archive_exports(out, native, runtime, cc, "vive_hls_sample.h", "libvive_hls_sample.a",
                           [(module, ROOTS, (module,))], headers=HERE.glob("*_adapter.h"),
                           generated_header=True)


package = Package("hls-sample", "avformat/adaptive/hls_sample/ffmpeg.patch",
                  "libavformat/hls_sample_encryption", ROOTS, library, ("--enable-demuxer=hls",))
