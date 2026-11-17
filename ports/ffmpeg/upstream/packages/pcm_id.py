"""Select a linear PCM AVCodecID for every caller of libavformat's shared mapper."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from . import Package


HERE = Path(__file__).resolve().parents[2] / "pcm/format_id"


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("vive_pcm_id.h", "vive_pcm_id_adapter.h"):
        copyfile(HERE / name, out / name)
    return archive_exports(out, native, runtime, cc, "vive_pcm_id.h", "libvive_pcm_id.a",
                           [(HERE / "kind.vive", ("format_pcm_slot",), ())])


package = Package("pcm-id", "pcm/format_id/ffmpeg.patch", "libavformat/utils", ("format_pcm_slot",), library)
