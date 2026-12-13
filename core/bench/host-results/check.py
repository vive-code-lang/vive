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

    def run(*args, source=fixture):
        return json.loads(subprocess.check_output([vive, "run", source, *args]))

    with TemporaryDirectory() as tempdir:
        temp = Path(tempdir)
        entry = temp / "entry.vive"
        entry.write_text("pub fn main(input:bytes) -> count first:word\n  return input.len, input[0]\n")
        assert run("main", "hex:ff", source=entry) == {"status": "ok", "result": [1, 255]}
        assert run("main", "hex:", source=entry) == {"status": "err", "result": None}
        entry.write_text("pub fn main():f64 => 1.0\n")
        assert run(source=entry) == {"status": "ok", "result": 0x3ff0000000000000}
        entry.write_text("pub fn main() -> a b:word => 1,2\n")
        assert [row["word"] for row in run(source=entry)["rows"]] == [1, 2]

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

    assert run("three", "7") == {"status": "ok", "result": [7, 8, 9]}
    assert run("copy_pair", "hex:0123", "hex:0000") == {
        "status": "ok", "result": [], "mutableBytes": [[1, 35]]}
    inputs = ["hex:", "hex:ff", "2", "0", "24", "0"]
    refused = {"status": "err", "result": None, "error": 0x100000001, "mutableBytes": [[2]]}
    assert run("frame_shape", *inputs) == refused
    for name, argv, expected in [
        ("frame_shape", inputs, refused),
        ("missing", [], {"status": "ok", "result": 1}),
        ("advance", ["hex:0102", "0"], {"status": "ok", "result": 2, "edits": {"cursor": 1}}),
        ("advance", ["hex:0102", "1"], {"status": "err", "result": None, "edits": {"cursor": 2}}),
    ]:
        subprocess.run([vive, "opt", "probe", fixture, name, "--expect", json.dumps(expected), "--", *argv], check=True)
    print("native: two and three results, refused/faulted calls, result/view aliases and empty ranges passed")


if __name__ == "__main__":
    main()
