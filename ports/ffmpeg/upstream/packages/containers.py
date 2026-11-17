"""Registered container callbacks for stream timing, packet tables and seeking."""
from matroska.seek.native_build import library as matroska_archive
from mov.registered import build as mov
from ogg import registered_build as ogg
from vp8 import ivf_build as ivf
from . import Package


packages = (
    Package("oggopus", "ogg/registered.patch", "libavformat/oggparseopus",
            ogg.EXPORTS, ogg.library, ("--enable-demuxer=ogg",)),
    Package("ogglacing", "ogg/lacing.patch", "libavformat/oggdec",
            ogg.LACING, ogg.lacing_library, ("--enable-demuxer=ogg",)),
    Package("mkvseek", "matroska/seek/registered.patch", "libavformat/matroskadec",
            ("mkv_seek_index",), matroska_archive, ("--enable-demuxer=matroska",)),
    Package("mov", "mov/registered/ffmpeg.patch", "libavformat/mov",
            mov.NAMES, mov.library, ("--enable-demuxer=mov",)),
    Package("ivf", "vp8/ivf.patch", "libavformat/ivfdec",
            ("ivf_probe", "ivf_stream_fields", "ivf_packet_fields"), ivf.library, ("--enable-demuxer=ivf", "--enable-muxer=ivf"),
            additional_callers=(("libavformat/ivfenc", ("ivf_mux_mode", "ivf_write_header", "ivf_write_packet", "ivf_trailer")),)),
)
