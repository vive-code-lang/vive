"""Call the original and selected JPEG-LS functions with guarded complete JLSState storage."""
import argparse
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from bsf.annexb_build import SAN
from upstream.avclient import client_link


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "vive", "work"):
        p.add_argument("--" + name, type=Path, required=True)
    p.add_argument("--sanitize", action="store_true")
    a = p.parse_args()
    work = a.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    obj = work/"original-jpegls.o"
    renames = ["--redefine-sym", "ff_jpegls_init_state=original_init",
               "--redefine-sym", "ff_jpegls_reset_coding_parameters=original_reset"]
    subprocess.run(["objcopy", *renames, a.stock/"libavcodec/jpegls.o", obj], check=True)
    cmd = client_link(a.vive.resolve())
    exe = work/"state-check"
    cmd[cmd.index("ffprobe_g")] = str(exe)
    cmd[1:1] = [*(SAN if a.sanitize else ()), "-O2", "-I.", "-Isrc", str(HERE/"state_check.c")]
    cmd.insert(cmd.index("-lavcodec"), str(obj))
    subprocess.run(cmd, cwd=a.vive, check=True)
    subprocess.run([exe], check=True)
