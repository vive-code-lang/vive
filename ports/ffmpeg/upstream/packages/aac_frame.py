"""Register the raw AAC, ER and LATM access-unit decoders."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from . import Package

HERE = Path(__file__).resolve().parents[2] / "aac/frame"
ROOTS = ("aac_frame_bytes", "aac_frame_packet", "aac_frame_latm")


def library(out, native, cc, runtime):
    out.mkdir(exist_ok=True, parents=True)
    for header in ("vive_aac_frame.h", "aac_frame_adapter.h", "aac_frame_latm_adapter.h", "aac_synthesis_adapter.h", "aac_channel_adapter.h"):
        copyfile(HERE / header, out / header)
    source = HERE / "frame.vive"
    synthesis = HERE / "synthesis.vive"
    channels = HERE / "channels.vive"
    return archive_exports(out, native, runtime, cc, "vive_aac_frame.h", "libvive_aac_frame.a",
                           ((source, ROOTS, (source,)), (synthesis, ("aac_frame_synthesize",), (synthesis,)),
                            (channels, ("aac_frame_ics", "aac_frame_pair"), (channels,))))


package = Package("aac-frame", "aac/frame/ffmpeg.patch", "libavcodec/aac/aacdec", ("aac_frame_packet", "aac_frame_synthesize", "aac_frame_ics", "aac_frame_pair"),
                  library, ("--enable-decoder=aac,aac_fixed,aac_latm",),
                  configured_roots=(("CONFIG_AAC_LATM_DECODER", "aac_frame_latm"),))
