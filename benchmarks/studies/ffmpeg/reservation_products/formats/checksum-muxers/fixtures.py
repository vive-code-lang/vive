"""Original clock arguments, complete wires, and publicly retrievable FFmpeg inputs."""
from pathlib import Path
import json
import os
import tarfile
import tempfile
import urllib.request

HERE = Path(__file__).resolve().parent
FORMATS = ("hash", "md5", "streamhash", "framehash", "framemd5", "framecrc")
FILM_URL = "https://fate-suite.ffmpeg.org/tscc/oneminute.avi"
UPSTREAM = {"archive": ("ffmpeg-8.1.1.tar.xz", "https://ffmpeg.org/releases/ffmpeg-8.1.1.tar.xz"),
            "git": ("n8.1.1.tar.gz", "https://codeload.github.com/FFmpeg/FFmpeg/tar.gz/239f2c733de417201d7ad3b3b8b0d9b63285b2b1")}


def download(path, url):
    if not path.is_file():
        path.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=path.parent) as temp:
            part = Path(temp)/path.name
            urllib.request.urlretrieve(url, part)
            part.replace(path)
    return path


def film(cache, override=None):
    if override:
        return Path(override)
    if directory := os.environ.get("FATE_SAMPLES"):
        sample = Path(directory)/"tscc/oneminute.avi"
        if sample.is_file():
            return sample
    return download(Path(cache)/"assets/checksum-muxers/oneminute.avi", FILM_URL)


def clock_cases():
    return json.loads((HERE/"clock-cases.json").read_text())


def wires():
    with tarfile.open(HERE/"wires.tar.xz") as bundle:
        return {m.name.removesuffix(".gold"): bundle.extractfile(m).read() for m in bundle if m.isfile()}
