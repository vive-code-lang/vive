"""Compile a replacement FFmpeg unit and relink its configured program or a probe."""
import shlex
import subprocess
from pathlib import Path


def recipe(build, source, target):
    lines = subprocess.check_output(["make", "-snW", str(source), "V=1", target], cwd=build, text=True)
    command, = (shlex.split(line) for line in lines.splitlines() if f" -o {target} " in line)
    return command


def compile_unit(build, relative, source, output, flags=()):
    """Compile a replacement or a driver with the original unit's exact flags."""
    relative = Path(relative)
    upstream = (build / "src").resolve()
    original = upstream / relative
    command = recipe(build, original, str(relative.with_suffix(".o")))
    replacements = {str(relative): source, str(relative.with_suffix(".o")): output,
                    str(relative.with_suffix(".d")): output.with_suffix(".d")}
    for i, arg in enumerate(command):
        for suffix, path in replacements.items():
            if arg.endswith(suffix):
                command[i] = path
                break
    command[1:1] = [*flags, "-I", original.parent, "-I", upstream / relative.parts[0]]
    subprocess.run(command, cwd=build, check=True)


def relink(build, obj, executable, archives=(), probe=False, *, program="ffmpeg"):
    command = recipe(build, "libavcodec/libavcodec.a", program + "_g")
    if probe:
        command = [arg for arg in command if not (arg.startswith("fftools/") and arg.endswith(".o"))]
    command[command.index("-o") + 1] = executable
    command[1:1] = [obj]
    subprocess.run([*command, *archives], cwd=build, check=True)
