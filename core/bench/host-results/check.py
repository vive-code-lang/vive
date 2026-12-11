"""Exercise named word exports through their reference and C host interfaces."""

import argparse
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin-dir", type=Path, default=CORE / ".lake/build/bin")
    parser.add_argument("--sanitize", action="store_true")
    parser.add_argument("--rustc", help="also build the Rust caller with this compiler")
    args = parser.parse_args()
    native, vive = args.bin_dir / "nativeC", args.bin_dir / "vive"
    fixture = HERE / "results.vive"
    subprocess.run(["lake", "env", "lean", "--run", HERE / "Reference.lean"], cwd=CORE, check=True)
    with TemporaryDirectory() as tempdir:
        temp = Path(tempdir)
        units = []
        for name in ("frame_shape", "three", "one", "copy_pair"):
            unit = temp / f"{name}.c"
            with unit.open("w") as stream:
                subprocess.run([native, "export", fixture, name, "vive_" + name], stdout=stream, check=True)
            units.append(unit)
        bindings = ["--rust-bindings"] if args.rustc else []
        subprocess.run([native, "export-many", *bindings, fixture, temp, "frame_shape", "vive_frame_value",
                        "three", "vive_three_value", "named", "vive_named_value",
                        "--value-root", "vive_frame_value", "--value-root", "vive_three_value",
                        "--value-root", "vive_named_value"], check=True)
        units.extend(temp / (root + ".c") for root in ("vive_frame_value", "vive_three_value", "vive_named_value"))
        flags = ["-fsanitize=address,undefined", "-fno-sanitize-recover=all"] if args.sanitize else []
        host = temp / "host"
        subprocess.run([os.environ.get("CC", "cc"), "-std=c11", "-O2", *flags, "-I", CORE / "runtime", "-I", temp,
                        *units, HERE / "host.c", "-o", host], check=True)
        subprocess.run([host], check=True)
        if args.rustc:
            objects = []
            cc = os.environ.get("CC", "cc")
            for symbol in ("vive_frame_value", "vive_named_value"):
                obj = temp / (symbol + ".o")
                subprocess.run([cc, "-std=c11", "-O2", "-I", CORE / "runtime", "-c",
                                temp / (symbol + ".c"), "-o", obj], check=True)
                objects.extend(["-C", f"link-arg={obj}"])
            rust_host = temp / "rust-host"
            subprocess.run([args.rustc, "--edition=2024", HERE / "host.rs", "-C", f"linker={cc}",
                            *objects, "-o", rust_host], env=os.environ | {"VIVE_RESULT_DIR": str(temp)}, check=True)
            subprocess.run([rust_host], check=True)
        reused = temp / "vive_three_value.h"
        pointer = [native, "export-many", fixture, temp, "three", "vive_three_value"]
        subprocess.run(pointer, check=True)
        assert not reused.exists()
        if args.rustc:
            assert not (temp / "vive_three_value.rs").exists()
        authored = ("#include <stdbool.h>\n#include <stdint.h>\n"
                    "bool vive_three_value(uint64_t, uint64_t *, uint64_t *, uint64_t *);\n")
        reused.write_text(authored)
        subprocess.run(pointer, check=True)
        assert reused.read_text() == authored
        subprocess.run([os.environ.get("CC", "cc"), *flags, "-I", CORE / "runtime", "-include", reused, "-c", temp / "vive_three_value.c",
                        "-o", temp / "pointer.o"], check=True)
        missing = subprocess.run([native, "export", fixture, "missing", "vive_missing"], text=True, capture_output=True)
        assert missing.returncode and "'right' must be live on success" in missing.stderr, missing

    def run(*args):
        return json.loads(subprocess.check_output([vive, "run", fixture, *args]))

    assert run("three", "7") == {"status": "ok", "result": [7, 8, 9]}
    assert run("copy_pair", "hex:0123", "hex:0000") == {
        "status": "ok", "result": [], "mutableBytes": [[1, 35]]}
    inputs = ["hex:", "hex:ff", "2", "0", "24", "0"]
    refused = {"status": "err", "result": None, "mutableBytes": [[2]]}
    assert run("frame_shape", *inputs) == refused
    probe = json.loads(subprocess.check_output([vive, "opt", "probe", fixture, "frame_shape", "--", *inputs]))
    assert probe["match"] and probe["reference"] == refused, probe
    print("native: two and three results, refused/faulted calls, result/view aliases and empty ranges passed")


if __name__ == "__main__":
    main()
