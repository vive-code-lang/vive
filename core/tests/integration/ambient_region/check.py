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
                        "seeded_energy", "vive_seeded_energy", "relative_sample", "vive_relative_sample",
                        "magnitude_le", "vive_magnitude_le", "magnitude_be", "vive_magnitude_be",
                        "strided_energy", "vive_strided_energy",
                        "cast_le", "vive_cast_le", "cast_be", "vive_cast_be",
                        "encoded_energy", "vive_encoded_energy",
                        "--trust-foreign-module", source], check=True)
        integers = HERE / "integers.vive"
        subprocess.run([CORE / ".lake/build/bin/nativeC", "export-many", integers, work,
                        "integer_projection", "vive_integer_projection", "signed_samples", "vive_signed_samples",
                        "--trust-foreign-module", integers], check=True)
        for flags in ([], ["-ffp-contract=off"], ["-fno-signed-zeros"]):
            program = work / "energy"
            subprocess.run([cc, "-std=c11", "-O3", "-fno-math-errno", *flags, "-I", CORE / "runtime",
                            *sorted(work.glob("*.c")), HERE / "oracle.c", HERE / "integers.c", HERE / "check.c",
                            "-lm", "-o", program], check=True)
            subprocess.run([program], check=True)
