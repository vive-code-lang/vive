"""Record a single original Callgrind interval or exercise its output check directly."""
from collections import Counter
from pathlib import Path
import re
import subprocess
import time


def observe(command, path, *, marker=None, check=False, expected=None):
    command = list(map(str, command))
    if not check:
        options = ["--collect-atstart=no", "--toggle-collect=" + marker] if marker else ["--instr-atstart=no"]
        command = ["valgrind", "--tool=callgrind", *options, "--callgrind-out-file=" + str(path), *command]
    start = time.monotonic()
    with subprocess.Popen(command, stdout=subprocess.PIPE, stderr=subprocess.PIPE) as process:
        stdout, stderr = process.communicate()
        if process.returncode:
            raise RuntimeError(f"{command}: {stderr.decode(errors='replace')}")
        result = dict(argv=command, pid=process.pid, wall_seconds=time.monotonic() - start)
        if expected is None:
            result["stdout"] = stdout.decode().strip()
        elif stdout != expected:
            raise ValueError(f"{command[0]} returned different output bytes")
        else:
            result["stdout_bytes"] = len(stdout)
    if not check:
        result["guest_Ir"] = int(re.search(rb"^totals: (\d+)", Path(path).read_bytes(), re.M)[1])
    return result


def roles(comparison, historical, shipping):
    if comparison == "historical":
        return historical
    if comparison == "shipping":
        return shipping
    return historical + shipping

def call_counts(profile, prefixes):
    """Read dynamic calls to named functions from Callgrind edges."""
    names, calls = {}, Counter()
    callee = None
    for line in profile.read_text().splitlines():
        if line.startswith(("fn=", "cfn=")):
            index, _, name = line.split("=", 1)[1].partition(" ")
            if name:
                names[index] = name
            if line.startswith("cfn="):
                callee = index
        elif line.startswith("calls="):
            calls[callee] += int(line[6:].split()[0])
    return {names[index]: count for index, count in calls.items()
            if names.get(index, "").startswith(prefixes)}


def lut_calls(profile):
    return call_counts(profile, ("vive_lut_", "lut_planar_", "lut_packed_"))
