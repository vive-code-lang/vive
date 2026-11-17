"""Link a public libavcodec test client against the FFmpeg product it exercises."""
from pathlib import Path
import shlex
import subprocess

from .avclient import client_link


def compile_client(build, source, output, *, cc=None, flags=(), archive=None):
    build = build.resolve()
    output = output.resolve()
    if (build / "ffprobe").is_file():
        command = client_link(build)
        command[command.index("ffprobe_g")] = str(output)
    else:
        # A reduced libavcodec-only product has no ffprobe link command.
        config = dict(line.split("=", 1) for line in (build / "ffbuild/config.mak").read_text().splitlines()
                      if "=" in line and not line.startswith("#"))
        command = [*shlex.split(config["CC"]), "-o", str(output), *shlex.split(config["LDFLAGS"]),
                   "libavcodec/libavcodec.a", "libavutil/libavutil.a",
                   *shlex.split(config["EXTRALIBS-avcodec"]), *shlex.split(config["EXTRALIBS-avutil"])]
    if archive is not None:
        # Keep the configured search paths for every other checked provider.
        # A source-mutation control supplies an alternate archive for just one.
        lib = "-l" + archive.stem.removeprefix("lib")
        override = str(archive.resolve())
        if lib in command:
            command = [override if arg == lib else arg for arg in command]
        else:
            command.append(override)
    driver = [cc] if cc else command[:1]
    subprocess.run([*driver, *flags, "-I.", "-Isrc", Path(source).resolve(), *command[1:]],
                   cwd=build, check=True)
    return output
