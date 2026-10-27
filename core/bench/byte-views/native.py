"""Compile a checked byte-view export and exercise its public C ABI."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin-dir", type=Path, default=CORE / ".lake/build/bin")
    parser.add_argument("--sanitize", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        temp = Path(directory)
        units = []
        for name in ("exercise", "reborrow", "guarded_byte", "shared_refusal"):
            unit = temp / f"{name}.c"
            with unit.open("w") as stream:
                subprocess.run([args.bin_dir / "nativeC", "export", HERE / "native.vive",
                                name, "vive_" + name], stdout=stream, check=True)
            units.append(unit)
        sanitize = ["-g", "-fsanitize=address,undefined", "-fno-sanitize-recover=all"] if args.sanitize else []
        subprocess.run([os.environ.get("CC", "cc"), "-std=c11", "-Werror=unused-label", "-O2", *sanitize, "-I", CORE / "runtime",
                        *units, HERE / "host.c", "-o", temp / "host"], check=True)
        subprocess.run([temp / "host"], check=True)
    print("native: byte boundaries, aliasing, refusal, and nested faults passed")


if __name__ == "__main__":
    main()
