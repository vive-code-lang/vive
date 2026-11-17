"""Shared elementary-stream demuxer callbacks used by audio, video, subtitles and data."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from . import Package


HERE = Path(__file__).resolve().parents[2] / "rawformat/demux"
MODULES = (("stream", "raw_stream_header"), ("packet", "raw_partial_packet"),
           ("mjpeg", "raw_mjpeg_probe"))
DEMUXERS = ("ac3,acm,adx,amr,amrnb,amrwb,apac,avs2,avs3,bonk,cavsvideo,data,dirac,dnxhd,"
            "dts,dvbsub,dvbtxt,eac3,flac,g722,h261,h263,h264,hevc,ingenient,ipu,loas,m4v,"
            "mjpeg,mjpeg_2000,mlp,mpegvideo,osq,sbc,shorten,tak,truehd,vc1,vvc,wsd")


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("raw_demux_vive.h", "raw_demux_native.h"):
        copyfile(HERE / name, out / name)
    groups = []
    for name, root in MODULES:
        source = HERE / (name + ".vive")
        groups.append((source, (root,), (source,) if name == "packet" else ()))
    return archive_exports(out, native, runtime, cc, "raw_demux_vive.h", "libvive_raw_demux.a", groups)


package = Package("raw-demux", "rawformat/demux/ffmpeg.patch", "libavformat/rawdec",
                  ("raw_stream_header", "raw_partial_packet"), library, ("--enable-demuxer=" + DEMUXERS,),
                  configured_roots=(("CONFIG_MJPEG_DEMUXER", "raw_mjpeg_probe"),))
