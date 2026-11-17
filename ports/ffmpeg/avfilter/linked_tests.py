"""Link filter API tests with the host libraries selected by a configured FFmpeg build."""
from pathlib import Path
import shlex
import subprocess


def linked_tests(build: Path, directory: Path, sources):
    dry = subprocess.check_output(["make", "-sn", "V=1", "-W", "fftools/ffmpeg.o", "ffmpeg_g"],
                                  cwd=build, text=True)
    link = next(shlex.split(line) for line in dry.splitlines() if "-o ffmpeg_g " in line)
    out = link.index("-o") + 1
    libraries = [arg for arg in link[out + 1:] if not (arg.startswith("fftools/") and arg.endswith(".o"))]
    for source in sources:
        binary = directory / source.stem
        subprocess.run([*link[:out], binary, "-I.", "-Isrc", source, *libraries], cwd=build, check=True)
        yield binary
