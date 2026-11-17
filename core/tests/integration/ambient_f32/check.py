"""Compare the native operations with the host's floating environment."""
from pathlib import Path
import os
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]


def main():
    with tempfile.TemporaryDirectory() as work:
        work = Path(work)
        sources = []
        binary = Path(work) / "probe"
        for name, root, grants in (
            ("operations", "evaluate", [CORE / "std/ambient_f32.vive"]),
            ("wide", "evaluate64", [CORE / "std/ambient_f32.vive", CORE / "std/ambient_f64.vive", HERE / "wide.vive"]),
        ):
            source = work / (root + ".c")
            with source.open("wb") as output:
                subprocess.run([CORE / ".lake/build/bin/nativeC", "export", HERE / (name + ".vive"),
                                root, "vive_" + root, *(v for g in grants for v in ("--trust-foreign-module", g))],
                               stdout=output, check=True)
            sources.append(source)
        for flags in ([], ["-ffp-contract=off"]):
            subprocess.run([os.environ.get("CC", "clang"), "-std=c11", "-O2", "-frounding-math", *flags,
                            "-I", CORE / "runtime", *sources, HERE / "probe.c", HERE / "wide.c",
                            "-lm", "-o", binary], check=True)
            subprocess.run([binary], check=True)


if __name__ == "__main__":
    main()
