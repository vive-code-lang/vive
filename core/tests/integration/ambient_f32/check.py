"""Compare the native operations with the host's floating environment."""
from pathlib import Path
import os
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]


def main():
    with tempfile.TemporaryDirectory() as work:
        source = Path(work) / "operations.c"
        binary = Path(work) / "probe"
        with source.open("wb") as output:
            subprocess.run([CORE / ".lake/build/bin/nativeC", "export", HERE / "operations.vive",
                            "evaluate", "vive_evaluate", "--trust-foreign-module", CORE / "std/ambient_f32.vive"],
                           stdout=output, check=True)
        subprocess.run([os.environ.get("CC", "clang"), "-std=c11", "-O2", "-frounding-math",
                        "-I", CORE / "runtime", source, HERE / "probe.c", "-lm", "-o", binary], check=True)
        subprocess.run([binary], check=True)


if __name__ == "__main__":
    main()
