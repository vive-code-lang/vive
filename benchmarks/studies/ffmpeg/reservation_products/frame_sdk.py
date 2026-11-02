"""Build the stock FFmpeg SDK used by the frame encoder and audio framer observers."""
from pathlib import Path

from .sdk import configured

FLAGS = (
    "--disable-autodetect", "--disable-everything", "--disable-doc", "--disable-debug",
    "--disable-network", "--disable-ffplay", "--enable-ffmpeg", "--enable-ffprobe",
    "--enable-protocol=file,pipe", "--enable-demuxer=rawvideo,flv,pcm_s16le,pcm_f32le",
    "--enable-muxer=framecrc,rawvideo,pcm_s16le,pcm_f32le,nut,md5,framemd5,framehash,null,wav",
    "--enable-decoder=rawvideo,ffvhuff,nellymoser,pcm_s16le,pcm_f32le",
    "--enable-encoder=ffvhuff,rawvideo,pcm_s16le,pcm_f32le",
    "--enable-filter=asetnsamples,abuffer,abuffersink,aresample,buffer,buffersink,format,scale",
)


def stock(cache: Path, origin: str, archive: Path, cc: str, jobs: int):
    root = cache / "historical/reservation-products/frame-sdk" / origin
    return configured(root, archive, cc, FLAGS, jobs)
