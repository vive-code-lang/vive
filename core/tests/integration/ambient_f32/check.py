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
        policy = HERE / "policy.vive"
        source = work / "policy.c"
        with source.open("wb") as output:
            subprocess.run([CORE / ".lake/build/bin/nativeC", "export", policy, "policy", "vive_policy",
                            "--trust-foreign-module", policy], stdout=output, check=True)
        cc = [os.environ.get("CC", "clang"), "-std=c11", "-O3"]
        driver = work / "driver.o"
        strict = work / "strict.o"
        subprocess.run([*cc, "-frounding-math", "-c", HERE / "policy.c", "-o", driver], check=True)
        subprocess.run([*cc, "-frounding-math", "-DSTRICT_REFERENCE", "-c", HERE / "policy.c",
                        "-o", strict], check=True)
        for flags in ([], ["-fno-signed-zeros", "-fno-math-errno"]):
            subprocess.run([*cc, *flags, "-DREFERENCE", "-I", CORE / "runtime",
                            source, HERE / "policy.c", driver, strict, "-lm", "-o", binary], check=True)
            subprocess.run([binary], check=True)
        with (work / "checked.h").open("wb") as output:
            subprocess.run([CORE / ".lake/build/bin/nativeC", "export-local", policy, "policy", "vive_policy",
                            "--trust-foreign-module", policy], stdout=output, check=True)
        subprocess.run([*cc, "-I", work, "-I", CORE / "runtime", HERE / "embed.c", "-lm", "-o", binary], check=True)
        subprocess.run([binary], check=True)


if __name__ == "__main__":
    main()
