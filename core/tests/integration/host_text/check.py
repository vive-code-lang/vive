"""Check generic host text policies and escaped Rust names."""
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
EXPORT = CORE / "tools/rust_host.py"


def main():
    with tempfile.TemporaryDirectory(prefix="vive-host-text-") as name:
        out = Path(name)
        for source, procedure, driver, variable, expected in (
            ("equal.vive", "equal_pair", "driver.rs", "VIVE_TEXT_EQUALITY_MODULE",
             "4490 independent complete-byte equality histories; 8980 policy observations\n"),
            ("record.vive", "read_value", "record_driver.rs", "VIVE_TEXT_RECORD_MODULE", ""),
            ("names.vive", "difference", "names.rs", "VIVE_NAMES_MODULE", ""),
        ):
            generated = out / (procedure + ".rs")
            emitted = subprocess.run([EXPORT, "export", HERE / source, procedure],
                                     capture_output=True, text=True, check=True, timeout=120)
            generated.write_text(emitted.stdout)
            binary = out / procedure
            subprocess.run([CORE / "tools/rust_host.py", "rustc", "--edition=2021",
                            "-Awarnings", "-Copt-level=2", HERE / driver, "-o", binary],
                           env={**os.environ, variable: str(generated)}, check=True, timeout=120)
            result = subprocess.run([binary], capture_output=True, text=True,
                                    check=True, timeout=120)
            if emitted.stderr or result.stderr or result.stdout != expected:
                raise ValueError("unexpected generic host text result: " + procedure)
    print("Generic host text policies and Rust name resolution passed.")


if __name__ == "__main__":
    main()
