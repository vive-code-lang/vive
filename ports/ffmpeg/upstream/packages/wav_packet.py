"""Shared registered packet and seek callbacks for RIFF WAV and Sony Wave64."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from . import Package


HERE = Path(__file__).resolve().parents[2] / "wav/packet"
ROOTS = ("wav_registered_packet", "wav_registered_seek")


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    copyfile(HERE / "wav_packet_exports.h", out / "wav_packet_exports.h")
    copyfile(HERE / "host.h", out / "vive_wav_packet_host.h")
    source = HERE / "read.vive"
    grants = (source, HERE / "smv.vive", HERE.parents[1] / "avformat/packet/read.vive")
    return archive_exports(out, native, runtime, cc, "wav_packet_exports.h", "libvive_wav_packet.a",
                           [(source, ("wav_registered_packet_check", *ROOTS), grants)])


package = Package("wav-packet", "wav/packet/ffmpeg.patch", "libavformat/wavdec", ROOTS, library,
                  ("--enable-demuxer=wav,w64,spdif", "--enable-decoder=pcm_s16le,smvjpeg"))
