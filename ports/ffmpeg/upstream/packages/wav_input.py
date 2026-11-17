"""Shared input setup, packet sizing and IEC61937 probing for WAV and Sony Wave64."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from . import Package


HERE = Path(__file__).resolve().parents[2] / "wav/input"
ROOTS = ("wav_input_probe", "wav_input_max", "wav_input_spdif")


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    copyfile(HERE / "vive_wav_input.h", out / "vive_wav_input.h")
    copyfile(HERE / "host.h", out / "vive_wav_input_adapter.h")
    settings, spdif = HERE / "settings.vive", HERE / "spdif.vive"
    return archive_exports(out, native, runtime, cc, "vive_wav_input.h", "libvive_wav_input.a",
                           [(settings, ROOTS[:2], (settings,)), (spdif, ROOTS[2:], (spdif,))])


package = Package("wav-input", "wav/input/ffmpeg.patch", "libavformat/wavdec", ROOTS, library,
                  ("--enable-demuxer=wav,w64,spdif", "--enable-decoder=pcm_s16le,ac3,dca"))
