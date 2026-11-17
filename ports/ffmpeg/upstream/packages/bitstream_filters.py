"""Registered packet-conversion filters with their original libavcodec callers."""
from bsf.h264_annexb import build as h264
from bsf.hevc_annexb import build as hevc
from bsf.mjpeg2jpeg import build as jpeg
from bsf.mjpegadump import build as mjpega
from bsf.mpeg4_unpack import build as mpeg4
from bsf.pcm_rechunk import build as pcm
from bsf.vp9_raw_reorder import build as vp9
from bsf.vvc_annexb import build as vvc
from . import Package, external_archive, roots


def packet_filter(feature, source, name):
    return Package(feature, f"bsf/{source.HERE.name}/ffmpeg.patch", f"libavcodec/bsf/{name}",
                   roots(source.GROUPS), external_archive(source.library), ("--enable-bsf=" + name,))


def rechunk(link, compiler, cc, runtime):
    return pcm.library(link, runtime.parent, cc, native=compiler)


packages = (
    packet_filter("h264-annexb", h264, "h264_mp4toannexb"),
    packet_filter("hevc-annexb", hevc, "hevc_mp4toannexb"),
    packet_filter("vvc-annexb", vvc, "vvc_mp4toannexb"),
    packet_filter("mjpeg2jpeg", jpeg, "mjpeg2jpeg"),
    packet_filter("mjpegadump", mjpega, "mjpega_dump_header"),
    packet_filter("mpeg4-unpack", mpeg4, "mpeg4_unpack_bframes"),
    Package("pcm-rechunk", "bsf/pcm_rechunk/ffmpeg.patch", "libavcodec/bsf/pcm_rechunk",
            roots(pcm.EXPORTS), rechunk, ("--enable-bsf=pcm_rechunk",)),
    Package("vp9-reorder", "bsf/vp9_raw_reorder/ffmpeg.patch", "libavcodec/bsf/vp9_raw_reorder",
            tuple(name for _, group, _ in vp9.groups for name in group),
            external_archive(vp9.library), ("--enable-bsf=vp9_raw_reorder",)),
)
