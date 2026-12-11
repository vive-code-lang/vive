"""Exercise uncounted invariant motion and strength reduction through both native exports."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin-dir", type=Path, default=CORE / ".lake/build/bin")
    args = parser.parse_args()
    source = HERE / "motion.vive"
    run = subprocess.run
    with tempfile.TemporaryDirectory(prefix="vive-loop-motion-") as tmp:
        out = Path(tmp)
        rows = out / "reference"
        with rows.open("w") as expected:
            run([args.bin_dir / "loopPlans", "motion", source], stdout=expected, check=True)
        run([args.bin_dir / "nativeC", "export-many", "--rust-bindings", source, out,
             "observe_motion", "vive_motion", "--value-root", "vive_motion"], check=True)
        run([CORE / "tools/rust_host.py", "export-many", source, "observe_motion", out / "direct.rs"], check=True)
        obj = out / "vive_motion.o"
        run([os.environ.get("CC", "clang"), "-std=c11", "-O2", "-pthread", "-I", CORE / "runtime",
             "-c", out / "vive_motion.c", "-o", obj], check=True)
        driver = out / "driver"
        run([CORE / "tools/rust_host.py", "rustc", "--edition=2021", "-O", HERE / "motion.rs", "-C", f"link-arg={obj}",
             "-o", driver], env={**os.environ, "VIVE_TEST_EXPORTS": str(out)}, check=True)
        run([driver, rows], check=True)


if __name__ == "__main__":
    main()
