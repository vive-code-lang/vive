"""Build a private decoder probe with the selected FFmpeg translation unit's flags."""
import subprocess

from avutil.backptr.build import recipe
from h26x.hevc_scaling.check import relink


def decoder_trace(build, driver, out, expected=()):
    stem = "libavcodec/hevc/hevcdec"
    source = (build / "src").resolve() / (stem + ".c")
    command = recipe(build, source, stem + ".o")
    obj = out.with_suffix(".o")
    replacements = {".c": driver, ".d": out.with_suffix(".d"), ".o": obj}
    for i, arg in enumerate(command):
        for ext, path in replacements.items():
            if arg.endswith(stem + ext):
                command[i] = path
                break
    subprocess.run(command, cwd=build, check=True)
    if expected:
        imports = subprocess.check_output(["nm", "-u", obj], text=True)
        for name in expected:
            if name not in imports:
                raise ValueError(f"{build} did not import {name} in its HEVC decoder")
    relink(build, obj, out, probe=True)
    return subprocess.check_output([out]).splitlines()
