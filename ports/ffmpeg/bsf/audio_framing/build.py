"""Build the checked workers for the registered AHX and Opus bitstream filters."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
AHX = ("bsf_ahx_init", "bsf_ahx_packet", "bsf_ahx_pad")
OPUS = ("bsf_opus_init", "bsf_opus_packet")


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    header = "vive_bsf_audio_framing.h"
    for name in (header, "ahx_adapter.h"):
        copyfile(HERE / name, out / name)
    source = HERE / "audio.vive"
    return archive_exports(out, native, runtime, cc, header, "libvive_bsf_audio_framing.a",
                           [(source, AHX + OPUS, (source,))])
