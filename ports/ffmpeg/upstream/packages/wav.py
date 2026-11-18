"""Registered ordinary RIFF, RIFX, RF64 and BW64 inputs and RIFF/RF64 outputs."""
from wav.build import INPUT, OUTPUT, reader, writer
from . import Package


packages = (
    Package("wav-demux", "wav/demux/ffmpeg.patch", "libavformat/wavdec", (), reader,
            ("--enable-demuxer=wav", "--enable-decoder=pcm_s16le,smvjpeg,xma2"),
            configured_roots=tuple(("CONFIG_WAV_DEMUXER", root) for root in INPUT)),
    Package("wav-mux", "wav/mux/ffmpeg.patch", "libavformat/wavenc", (), writer,
            ("--enable-muxer=wav", "--enable-encoder=pcm_s16le"),
            configured_roots=tuple(("CONFIG_WAV_MUXER", root) for root in OUTPUT)),
)
