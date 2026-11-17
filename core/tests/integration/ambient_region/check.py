"""Compare an ordered window reduction with its host compiler's native loop."""
from pathlib import Path
import os
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]


if __name__ == "__main__":
    cc = os.environ.get("CC", "clang")
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        source = HERE / "energy.vive"
        subprocess.run([CORE / ".lake/build/bin/nativeC", "export-many", source, work,
                        "energy", "vive_energy", "network_energy", "vive_network_energy",
                        "seeded_energy", "vive_seeded_energy",
                        "--trust-foreign-module", source], check=True)
        for flags in ([], ["-ffp-contract=off"]):
            program = work / "energy"
            subprocess.run([cc, "-std=c11", "-O3", "-fno-math-errno", *flags, "-I", CORE / "runtime",
                            *sorted(work.glob("*.c")), HERE / "oracle.c", HERE / "check.c",
                            "-lm", "-o", program], check=True)
            subprocess.run([program], check=True)
