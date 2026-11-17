"""Build a private decoder probe with the selected FFmpeg translation unit's flags."""
import subprocess

from upstream.native_probe import compile_unit, relink


def decoder_trace(build, driver, out, expected=()):
    obj = out.with_suffix(".o")
    compile_unit(build, "libavcodec/hevc/hevcdec.c", driver, obj)
    if expected:
        imports = subprocess.check_output(["nm", "-u", obj], text=True)
        for name in expected:
            if name not in imports:
                raise ValueError(f"{build} did not import {name} in its HEVC decoder")
    relink(build, obj, out, probe=True)
    return subprocess.check_output([out]).splitlines()
