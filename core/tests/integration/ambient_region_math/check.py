"""Compare admitted native libm maps and refused scalar prefixes with isolated C oracles."""
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]


if __name__ == "__main__":
    native = Path(os.environ.get("VIVE_NATIVE", CORE / ".lake/build/bin/nativeC"))
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        source = HERE / "curves.vive"
        names = [prefix + fn + "_" + order for prefix in ("", "scalar_")
                 for fn in ("power", "pivot") for order in ("le", "be")]
        roots = [item for name in names for item in (name, f"vive_{name}")]
        subprocess.run([native, "export-many", source, work, *roots, "--trust-foreign-module", source], check=True)
        for flags in ([], ["-ffp-contract=off"]):
            executable = work / "curves"
            subprocess.run([os.environ.get("CC", "clang"), "-std=c11", "-O3", "-fno-math-errno", *flags,
                            "-I", CORE / "runtime", *sorted(work.glob("*.c")), HERE / "oracle.c",
                            HERE / "check.c", "-lm", "-o", executable], check=True)
            subprocess.run([executable], check=True)
