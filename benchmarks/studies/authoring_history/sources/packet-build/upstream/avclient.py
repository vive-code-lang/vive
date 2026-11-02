"""Use a pinned FFmpeg build's libraries and platform link flags for a Vive CLI."""
import shlex
import subprocess


def client_link(build):
    version = subprocess.check_output([build / "ffprobe", "-version"], text=True).splitlines()[0]
    if not version.startswith("ffprobe version 8.1.1 "):
        raise ValueError(f"expected the pinned FFmpeg 8.1.1 build, found {version}")
    lines = subprocess.check_output(["make", "-snW", "libavformat/libavformat.a", "V=1", "ffprobe_g"],
                                    cwd=build, text=True).splitlines()
    link, = [shlex.split(line) for line in lines if " -o ffprobe_g " in line]
    return [arg for arg in link if not (arg.startswith("fftools/") and arg.endswith(".o"))]
