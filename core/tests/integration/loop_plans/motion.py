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
    parser.add_argument("--lake", default="lake")
    args = parser.parse_args()
    source = HERE / "motion.vive"
    run = subprocess.run
    with tempfile.TemporaryDirectory(prefix="vive-loop-motion-") as tmp:
        out = Path(tmp)
        rows = out / "reference"
        with rows.open("w") as expected:
            run([args.lake, "env", "lean", "--run", HERE / "MotionRows.lean", source],
                cwd=CORE, stdout=expected, check=True)
        run([args.bin_dir / "nativeC", "export-many", "--rust-bindings", source, out,
             "observe_motion", "vive_motion", "--value-root", "vive_motion"], check=True)
        run([CORE / "tools/rust_host.py", "export-many", source, "observe_motion", out / "direct.rs"], check=True)
        objects = []
        for unit in [out / "vive_motion.c", CORE / "runtime/runtime.c"]:
            obj = out / (unit.stem + ".o")
            run([os.environ.get("CC", "clang"), "-std=c11", "-O2", "-pthread", "-I", CORE / "runtime",
                 "-c", unit, "-o", obj], check=True)
            objects.extend(["-C", f"link-arg={obj}"])
        driver = out / "driver"
        run([CORE / "tools/rust_host.py", "rustc", "--edition=2021", "-O", HERE / "motion.rs", *objects, "-C", "link-arg=-pthread",
             "-o", driver], env={**os.environ, "VIVE_TEST_EXPORTS": str(out)}, check=True)
        run([driver, rows], check=True)


if __name__ == "__main__":
    main()
