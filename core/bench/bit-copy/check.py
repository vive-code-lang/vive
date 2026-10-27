"""Run the MSB-first copy against independent bit placement at protected page boundaries."""
import argparse
from pathlib import Path
import shlex
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--native", type=Path, default=CORE/".lake/build/bin/nativeC")
    p.add_argument("--cc", default="cc", help="compiler and optional target flags")
    p.add_argument("--runner", default="", help="optional target emulator command")
    p.add_argument("--sanitize", action="store_true")
    a = p.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        w = Path(tmp)
        subprocess.run([a.native, "export-many", HERE/"copy.vive", w, "copy_bits", "vive_copy_bits"], check=True)
        flags = ["-fsanitize=address,undefined","-fno-sanitize-recover=all"] if a.sanitize else []
        subprocess.run([*shlex.split(a.cc), "-O2", *flags, "-I", CORE/"runtime", w/"vive_copy_bits.c",
                        HERE/"host.c", "-o", w/"test"], check=True)
        subprocess.run([*shlex.split(a.runner), w/"test"], check=True)
