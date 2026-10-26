"""Relink an archived hflip app with only its checked row replaced by a supplied C row."""
import argparse
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[5]
CACHE = ROOT / ".research-cache/ffmpeg"
RELEASE = CACHE / "releases/abffd1d6fa7d217657169c0d8a30acccc1e43e0b"
MEDIA = CACHE / "vive-media-windows-builtin/vive"
NATIVE = CACHE / "releases/3859745a7f5d4e7df23629f502516a61c447a75a/core/.lake/build/bin/nativeC"

# The original build determines source order, host macros and FFmpeg's real link line.
# Use its exact common objects/archive at the final link, swapping only hflip_row.o.
WRAPPER = '''#!/usr/bin/env python3
import os, shutil, sys
from pathlib import Path
args = sys.argv[1:]
common = Path(os.environ["HFLIP_ARCHIVE"])
if "-c" in args:
    source = args.index("-c") + 1
    if Path(args[source]).name == "hflip_row.c":
        args[source] = os.environ["HFLIP_SOURCE"]
    else:
        target = Path(args[args.index("-o") + 1])
        shutil.copyfile(common / target.name, target)
        sys.exit(0)
else:
    for index, arg in enumerate(args):
        name = Path(arg).name
        if (name.endswith(".o") and name != "hflip_row.o") or name == "libvive_g711.a":
            if (common / name).is_file():
                args[index] = str(common / name)
os.execvp("cc", ["cc", *args])
'''


def build(source, profile, output):
    original = RELEASE / profile
    output.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(prefix="hflip-c-compiler-") as tmp:
        wrapper = Path(tmp) / "cc"
        wrapper.write_text(WRAPPER)
        wrapper.chmod(0o755)
        command = [sys.executable, RELEASE / "ports/ffmpeg/build.py", "--cc", wrapper,
                   "--native-c", NATIVE, "--ffmpeg-build", MEDIA, "--out", output]
        if profile.startswith("diagnostic"):
            command.append("--transcode-test-hooks")
        if profile.endswith("-sanitized"):
            command.append("--sanitize")
        subprocess.run(command, check=True, env={**os.environ, "HFLIP_SOURCE": str(source.resolve()),
                                                 "HFLIP_ARCHIVE": str(original)})
    expected = {p.name for p in original.glob("*.o")} - {"hflip_row.o"}
    generated = {p.name for p in output.glob("*.o")} - {"hflip_row.o"}
    if expected != generated:
        raise ValueError("Common object set differs from the checked release")
    for name in sorted(expected):
        if (original / name).read_bytes() != (output / name).read_bytes():
            raise ValueError(f"Unexpected common object difference in {name}")
    print(f"{len(expected)} common objects reused byte-for-byte; archived objects and G.711 library used at link")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--source", type=Path, required=True)
    p.add_argument("--profile", choices=("public", "diagnostic", "public-sanitized", "diagnostic-sanitized"), default="public")
    p.add_argument("--out", type=Path, required=True)
    a = p.parse_args()
    build(a.source, a.profile, a.out.resolve())
