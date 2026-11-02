"""Build the stock image codec registrations shared by BMP and Aura2."""
from pathlib import Path
import shutil
import tempfile
import urllib.request

from reservation_products.sdk import configured


FLAGS = (
    "--disable-everything", "--disable-autodetect", "--disable-network", "--disable-doc",
    "--disable-debug", "--disable-ffplay", "--enable-ffmpeg", "--enable-ffprobe",
    "--enable-zlib", "--enable-protocol=file,pipe",
    "--enable-demuxer=avi,image2,image2pipe,image_bmp_pipe,image_png_pipe,rawvideo",
    "--enable-muxer=image2pipe,rawvideo,framecrc,null",
    "--enable-decoder=aura2,bmp,png,rawvideo", "--enable-encoder=bmp,rawvideo,wrapped_avframe",
    "--enable-parser=bmp", "--enable-filter=format,scale,null",
)


def fetch(path, url):
    if path.is_file():
        return path
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=path.parent) as temp:
        pending = Path(temp) / "payload"
        with urllib.request.urlopen(url, timeout=60) as remote, pending.open("wb") as output:
            shutil.copyfileobj(remote, output)
        pending.replace(path)
    return path


def stock(cache, origin, archive, compiler, jobs, supplied=None):
    if supplied:
        return (supplied / "src").resolve(), supplied
    url = ("https://codeload.github.com/FFmpeg/FFmpeg/tar.gz/239f2c733de417201d7ad3b3b8b0d9b63285b2b1"
           if origin == "git" else "https://ffmpeg.org/releases/ffmpeg-8.1.1.tar.xz")
    archive_name = "n8.1.1.tar.gz" if origin == "git" else "ffmpeg-8.1.1.tar.xz"
    archive = fetch(archive or cache / archive_name, url)
    output = cache / "historical/reservation-products/image-codec-sdk" / origin
    return configured(output, archive, compiler, FLAGS, jobs)
