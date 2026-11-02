"""Fetch a pinned public FFmpeg source distribution or FATE sample into the study cache."""
import shutil
import urllib.request


def fetch(path, url):
    if not path.is_file():
        path.parent.mkdir(parents=True, exist_ok=True)
        part = path.with_suffix(path.suffix+'.part')
        with urllib.request.urlopen(url) as response, part.open('wb') as output:
            shutil.copyfileobj(response, output)
        part.replace(path)
    return path

