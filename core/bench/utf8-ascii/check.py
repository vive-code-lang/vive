"""Compare borrowed ASCII queries and in-place case changes with Rust and Core Reference."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from host_oracle import reference, rust_profiles


CASES = {
    "borrowed": ("pair.vive", "ascii_pair", "vive_ascii_pair", "stock.rs", "Reference.lean"),
    "mutation": ("mutate.vive", "ascii_case_history", "vive_ascii_case", "mutate_stock.rs", "MutateReference.lean"),
}


def check(name, issuer, output, cc, rustc):
    source, entry, symbol, stock, reader = CASES[name]
    source = HERE / source
    bins = issuer / ".lake/build/bin"
    output.mkdir()
    (output / "check.txt").write_bytes(subprocess.check_output([bins / "vive", "check", source]))
    (output / "unit.c").write_bytes(subprocess.check_output([bins / "nativeC", "export", source, entry, symbol]))
    profiles = rust_profiles(output, HERE / stock, [HERE / (name + ".c")],
                             [output, issuer / "runtime", HERE.parent / "owned-vector"], cc, rustc)
    tape = output / "rust-reference.tsv"
    tape.write_bytes(subprocess.check_output([output / "release/oracle", "reference"]))
    replay = reference(issuer, HERE / reader, source, tape)
    (output / "reference.txt").write_text(replay + "\n")
    return dict(profiles=profiles, reference=replay)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("issuer", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--case", choices=CASES, action="append")
    args = parser.parse_args()
    issuer, output = args.issuer.resolve(), args.output.resolve()
    cc, rustc = os.getenv("CC", "clang"), os.getenv("RUSTC", "rustc")
    output.mkdir()
    results = {name: check(name, issuer, output / name, cc, rustc) for name in args.case or CASES}
    report = dict(source=subprocess.check_output(["git", "-C", HERE, "rev-parse", "HEAD"], text=True).strip(),
                  issuer=subprocess.check_output(["git", "-C", issuer, "rev-parse", "HEAD"], text=True).strip(),
                  rust=subprocess.check_output([rustc, "--version"], text=True).strip(),
                  cc=subprocess.check_output([cc, "--version"], text=True).splitlines()[0], cases=results)
    (output / "qualification.json").write_text(json.dumps(report, indent=2) + "\n")
    for name, result in results.items():
        print(name, result["reference"])


if __name__ == "__main__":
    main()
