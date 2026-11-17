"""Registered Shorten decoder and raw SHN demuxer."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from . import Package


HERE = Path(__file__).resolve().parents[2] / "shorten"
MODULES = {
    "frames": ("shn_receive", "shn_close"),
    "header": ("shn_header",),
    "commands": ("shn_append", "shn_command"),
    "samples": ("shn_init_history", "shn_channel", "shn_plane"),
}
FLAGS = ("--enable-demuxer=shorten,nistsphere", "--enable-decoder=shorten",
         "--enable-muxer=pcm_u8,pcm_s16le", "--enable-encoder=pcm_u8,pcm_s16le",
         "--enable-filter=aresample,aformat")


def decoder(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("shorten_exports.h", "shorten_registered.h"):
        copyfile(HERE / "decoder" / name, out / name)
    groups = []
    for name, roots in MODULES.items():
        source = HERE / "decoder" / (name + ".vive")
        groups.append((source, roots, (source,) if name == "frames" else ()))
    return archive_exports(out, native, runtime, cc, "shorten_exports.h", "libvive_shorten_decode.a", groups)


def demuxer(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    header = "shorten_format_exports.h"
    copyfile(HERE / "format" / header, out / header)
    source = HERE / "format/probe.vive"
    return archive_exports(out, native, runtime, cc, header, "libvive_shorten_format.a",
                           [(source, ("shorten_probe",), ())])


packages = (
    Package("shorten-decode", "shorten/decoder/registered.patch", "libavcodec/shorten",
            tuple(root for roots in MODULES.values() for root in roots), decoder, FLAGS),
    Package("shorten-format", "shorten/format/registered.patch", "libavformat/shortendec",
            ("shorten_probe",), demuxer, FLAGS),
)
