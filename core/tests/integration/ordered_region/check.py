"""Compare loop-carried native arithmetic with the selected compiler's scalar-order fold."""
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]


if __name__ == "__main__":
    source = HERE / "windows.vive"
    with tempfile.TemporaryDirectory() as tmp:
        out = Path(tmp)
        native = os.environ.get("VIVE_NATIVE", CORE / ".lake/build/bin/nativeC")
        subprocess.run([native, "export-many", source, out, "dot", "vive_dot", "windows", "vive_windows",
                        "--trust-foreign-module", source], check=True)
        for flags in ([], ["-ffp-contract=off"]):
            program = out / "ordered"
            subprocess.run([os.environ.get("CC", "clang"), "-std=c11", "-O3", "-fno-math-errno", *flags,
                            "-I", CORE / "runtime", *sorted(out.glob("*.c")), HERE / "oracle.c", HERE / "check.c",
                            "-lm", "-o", program], check=True)
            subprocess.run([program], check=True)
