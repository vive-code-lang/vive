"""Compile an AddressSanitizer probe with a registered FFmpeg object's flags."""
import subprocess

from qoi_upstream_check import link_line
from upstream.registered_client import registered_object


def sanitized_client(build, unit, source, binary, *flags):
    obj = registered_object(build, unit, source, binary.with_suffix(".o"),
                            "-g", "-fno-omit-frame-pointer", "-fsanitize=address", *flags)
    cmd = [word for word in link_line(build) if not word.endswith(".o")]
    cmd[cmd.index("-o") + 1] = binary
    cmd[1:1] = ["-fsanitize=address", obj]
    subprocess.run(cmd, cwd=build, check=True)
    return binary
