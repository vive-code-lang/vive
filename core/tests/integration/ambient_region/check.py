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
                        "ordered_energy", "vive_ordered_energy", "network_ordered_energy", "vive_network_ordered_energy",
                        "watched_energy", "vive_watched_energy", "network_watched_energy", "vive_network_watched_energy",
                        "--trust-foreign-module", source], check=True)
        integers = HERE / "integers.vive"
        subprocess.run([CORE / ".lake/build/bin/nativeC", "export-many", integers, work,
                        "integer_projection", "vive_integer_projection", "signed_samples", "vive_signed_samples",
                        "less_row", "vive_less_row",
                        "--trust-foreign-module", integers], check=True)
        for flags in ([], ["-ffp-contract=off"]):
            program = work / "energy"
            subprocess.run([cc, "-std=c11", "-O3", "-fno-math-errno", *flags, "-I", CORE / "runtime",
                            *sorted(work.glob("*.c")), HERE / "oracle.c", HERE / "integers.c", HERE / "check.c",
                            "-lm", "-o", program], check=True)
            subprocess.run([program], check=True)
