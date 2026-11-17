"""Registered container callbacks for stream timing, packet tables and seeking."""
from matroska.seek.native_build import ROOTS as MATROSKA_SEEK_ROOTS, library as matroska_archive
from mov.registered import build as mov
from ogg import registered_build as ogg
from vp8 import ivf_build as ivf
from . import Package


packages = (
    Package("oggopus", "ogg/registered.patch", "libavformat/oggparseopus",
            ogg.CALLBACKS, ogg.library, ("--enable-demuxer=ogg",)),
    Package("ogglacing", "ogg/lacing.patch", "libavformat/oggdec",
            ogg.LACING, ogg.lacing_library, ("--enable-demuxer=ogg",)),
    Package("mkvseek", "matroska/seek/registered.patch", "libavformat/matroskadec",
            MATROSKA_SEEK_ROOTS, matroska_archive, ("--enable-demuxer=matroska",)),
    Package("mov", "mov/registered/ffmpeg.patch", "libavformat/mov",
            mov.NAMES, mov.library, ("--enable-demuxer=mov",)),
    Package("ivf", "vp8/ivf.patch", "libavformat/ivfdec",
            ivf.DEMUX, ivf.library, ("--enable-demuxer=ivf", "--enable-muxer=ivf"),
            additional_callers=(("libavformat/ivfenc", ivf.MUX),)),
)
