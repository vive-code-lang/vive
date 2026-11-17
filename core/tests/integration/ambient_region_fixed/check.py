"""Compare fixed polynomial tables and dynamic spans with separate native C references."""
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]

if __name__ == "__main__":
    src = HERE / "powers.vive"
    native = os.environ.get("VIVE_NATIVE", CORE / ".lake/build/bin/nativeC")
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        subprocess.run([native, "export-many", src, work, "fill_le", "vive_fill_le",
                        "fill_be", "vive_fill_be", "huge_window", "vive_huge_window",
                        "--trust-foreign-module", src], check=True)
        exe = work / "fixed"
        subprocess.run([os.environ.get("CC", "clang"), "-std=c11", "-O3", "-fno-math-errno",
                        "-I", CORE / "runtime", *sorted(work.glob("*.c")),
                        HERE / "reference.c", HERE / "check.c", "-lm", "-o", exe], check=True)
        subprocess.run([exe], check=True)
