"""Use a pinned FFmpeg build's libraries and platform link flags for a Vive CLI."""
import shlex
import subprocess


def client_link(build, *, cross_windows=False):
    target = "ffprobe_g.exe" if cross_windows else "ffprobe_g"
    if cross_windows:
        version = (build / "src/RELEASE").read_text().strip()
        pinned = version == "8.1.1"
    else:
        version = subprocess.check_output([build / "ffprobe", "-version"], text=True).splitlines()[0]
        pinned = version.startswith("ffprobe version 8.1.1 ")
    if not pinned:
        raise ValueError(f"expected the pinned FFmpeg 8.1.1 build, found {version}")
    lines = subprocess.check_output(["make", "-snW", "libavformat/libavformat.a", "V=1", target],
                                    cwd=build, text=True).splitlines()
    link, = [shlex.split(line) for line in lines if f" -o {target} " in line]
    return [arg for arg in link if not (arg.startswith("fftools/") and arg.endswith(".o"))]
