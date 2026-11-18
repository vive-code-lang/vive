"""Link a public libavcodec test client against the FFmpeg product it exercises."""
from pathlib import Path
import shlex
import subprocess

from .avclient import client_link, compile_command


def compile_client(build, source, output, *, cc=None, flags=(), archive=None):
    build = build.resolve()
    output = output.resolve()
    if (build / "libavformat/libavformat.a").is_file():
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


def compile_unit_probe(build, unit, probe, output, *, source=None, flags=()):
    """Compile a probe including VIVE_PROBE_SOURCE with its configured unit's flags."""
    build = build.resolve()
    output = output.resolve()
    impl = (source or build / "src" / unit).resolve()
    command, original = compile_command(build, unit)
    command[command.index(original)] = probe.resolve()
    command[1:1] = [f'-DVIVE_PROBE_SOURCE="{impl}"', *flags]
    obj = output.with_suffix(".o")
    command[command.index("-o") + 1] = obj
    if "-MF" in command:
        command[command.index("-MF") + 1] = output.with_suffix(".d")
    subprocess.run(command, cwd=build, check=True)
    return compile_client(build, obj, output)
