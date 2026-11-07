"""Qualify indexed text mutation using the Rust corpus from check.py."""
import argparse
from collections import Counter
import json
import os
from pathlib import Path
import subprocess
import sys

from check import HERE, run

sys.path.insert(0, str(HERE.parent))
from host_oracle import reference


def replay_histories(issuer, histories, output):
    operations = {5: "insert", 6: "remove", 7: "delete-range"}
    counts = Counter()
    tape = output / "indexed-reference.tsv"
    with (histories / "histories.txt").open() as inputs, (histories / "rust.txt").open() as expected, tape.open("w") as saved:
        for line, answer in zip(inputs, expected, strict=True):
            *args, original = line.split()
            op = int(args[2])
            if op not in operations:
                continue
            ok, attempts, *result = answer.split()
            raw = bytes.fromhex(original) if original != "-" else b""
            frame = bytes.fromhex(result[0]) if result else b""
            print(*args, ok, attempts, len(raw), *raw, *frame, file=saved)
            counts[operations[op]] += 1
    observed = reference(issuer, HERE / "Reference.lean", HERE / "workload.vive", tape)
    if observed != f"{sum(counts.values())} complete mutation frames":
        raise AssertionError(observed)
    return dict(counts)


def check_loans(bins):
    control = HERE / "indexed-scalar.vive"
    run([bins / "vive", "check", control])
    run([bins / "nativeC", "export", control, "main", "vive_indexed_control"])
    value = json.loads(run([bins / "nativeC", "reference", control, "main"]).stdout)
    if value != {"status": "ok", "result": 0x10ffff + ord("A")}:
        raise AssertionError(value)
    for filename in ("indexed-live-view.vive", "indexed-live-insert.vive"):
        source = HERE / filename
        for command in ([bins / "vive", "check", source], [bins / "nativeC", "reference", source, "bad"],
                        [bins / "nativeC", "export", source, "bad", "vive_indexed_control"]):
            result = subprocess.run(command, text=True, capture_output=True)
            if result.returncode != 1 or "'text' has a live read span or reference" not in result.stderr:
                raise AssertionError((command, result.returncode, result.stderr))


def qualify(issuer, histories, output, full_reference):
    output.mkdir()
    bins = issuer / ".lake/build/bin"
    source = HERE / "indexed-roundtrip.vive"
    run([bins / "vive", "check", source])
    (output / "unit.c").write_text(run([bins / "nativeC", "export", source, "scalar_roundtrip", "vive_roundtrip"]).stdout)
    profiles = {}
    for name, flags in (("release", ["-O3"]), ("fatal", ["-O2", "-fsanitize=address,undefined", "-fno-sanitize-recover=all"])):
        exe = output / name
        run([os.getenv("CC", "clang"), *flags, "-std=c11", "-I", issuer / "runtime", "-I", output,
             HERE / "indexed_roundtrip.c", "-o", exe])
        profiles[name] = run([exe, histories / "scalar-oracle.bin"]).stdout.strip()
    if not all(count == "1114115 attempts, 1112064 complete indexed scalar round trips" for count in profiles.values()):
        raise AssertionError(profiles)
    check_loans(bins)
    report = dict(source=run(["git", "-C", HERE, "rev-parse", "HEAD"]).stdout.strip(),
                  issuer=run(["git", "-C", issuer, "rev-parse", "HEAD"]).stdout.strip(),
                  modes=profiles)
    if full_reference:
        report["reference"] = replay_histories(issuer, histories, output)
    (output / "qualification.json").write_text(json.dumps(report, indent=2) + "\n")
    print(report)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("issuer", type=Path)
    parser.add_argument("histories", type=Path, help="completed output from check.py")
    parser.add_argument("output", type=Path)
    parser.add_argument("--full-reference", action="store_true",
                        help="replay every indexed history in addition to the boundary controls")
    args = parser.parse_args()
    qualify(args.issuer.resolve(), args.histories.resolve(), args.output.resolve(), args.full_reference)
