"""Compare checked string growth and contraction with Rust and the Reference allocator."""
import json
import os
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from core.bench.host_oracle import rust_profiles
from core.tests.integration.reference_cases import Call, check_calls


def run(*command):
    result = subprocess.run(command, text=True, capture_output=True)
    if result.returncode:
        raise RuntimeError(f"{command}: {result.stderr[-2200:]}{result.stdout[-600:]}")
    return result.stdout


def check_storage(issuer, source, tape):
    calls = []
    denied = 0
    for line in tape.splitlines():
        n, extra, action, first, stop, floor, failure, ok, accepted, size, cap, attempts, *raw = map(int, line.split())
        src, after = bytes(raw[:n]), bytes(raw[n:])
        assert len(raw) == 3 * n, line
        args = ("hex:" + src.hex(), "hex:" + "a5" * (2 * n), extra, action, first, stop, floor)
        calls.append(Call("text_storage", args, [accepted, size, cap] if ok else None, after=after,
                          fuel=800_000, deny=failure - 1, attempts=attempts))
        denied += 0 < failure <= attempts
    count = len(check_calls(source, calls, issuer))
    return f"{count} Rust storage cases, {denied} actual allocation refusals"


def main():
    issuer, output = map(Path, sys.argv[1:])
    output.mkdir()
    here = Path(__file__).resolve().parent
    source = here / "capacity.vive"
    core = here.parents[1]
    binaries = issuer / ".lake/build/bin"
    cc, rustc = os.environ["CC"], os.environ["RUSTC"]
    (output / "checked.txt").write_text(run(binaries / "vive", "check", source))
    unit = run(binaries / "nativeC", "export", source, "text_storage", "vive_text_storage")
    (output / "unit.c").write_text(unit)
    profiles = rust_profiles(output, here/"capacity_stock.rs", [here/"capacity_driver.c"],
                             [output, issuer/"runtime", core/"bench/owned-vector"], cc, rustc)
    oracle = output / "release/oracle"
    tape = run(oracle, "reference")
    (output / "rust-reference.tsv").write_text(tape)
    replay = check_storage(issuer, source, tape)
    reference = json.loads(run(binaries / "nativeC", "reference", source, "main"))
    fixture = int(run(oracle, "fixture"))
    assert reference == {"status": "ok", "result": fixture}
    receipt = {
        "source": run("git", "-C", core, "rev-parse", "HEAD").strip(),
        "issuer": run("git", "-C", issuer, "rev-parse", "HEAD").strip(),
        "rustc": run(rustc, "--version").strip(),
        "cc": run(cc, "--version").splitlines()[0],
        "profiles": profiles, "replay": replay, "fixture": fixture,
    }
    (output / "qualification.json").write_text(json.dumps(receipt, indent=2)+"\n")
    print(receipt)


if __name__ == "__main__":
    main()
