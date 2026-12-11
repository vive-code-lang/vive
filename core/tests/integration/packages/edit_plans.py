"""Exercise incremental package builds after source and toolchain edits."""
import ctypes
import json
import subprocess

from check import ROOT, replay

driver = ROOT / "vive"


def build(work, stage):
    result = subprocess.check_output([driver, "build", work, "--cache", work/"cache", "-o", work/f"{stage}.so"])
    return json.loads(result)


def value(lib, name, n):
    word = ctypes.c_uint64
    call = getattr(lib, "vive_" + name)
    call.argtypes, call.restype = (word, ctypes.POINTER(word)), ctypes.c_bool
    out = word(99)
    return call(n, out), out.value


def emit(work, cache, *flags):
    out = work / "out"
    info = json.loads(subprocess.check_output(
        [driver, "package", "emit", work, "--cache", work / cache, "-o", out, *flags]))
    return info["planned"], {p.name: p.read_bytes() for p in out.iterdir() if p.is_file()}


if __name__ == "__main__":
    replay(__file__)
    print("Incremental package builds passed.")
