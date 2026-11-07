"""Compare checked string growth and contraction with Rust and the Reference allocator."""
import json
import os
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from host_oracle import reference as replay_reference, rust_profiles



def run(*command):
    result = subprocess.run(command, text=True, capture_output=True)
    if result.returncode:
        raise RuntimeError(f"{command}: {result.stderr[-2200:]}{result.stdout[-600:]}")
    return result.stdout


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
    tape = output / "rust-reference.tsv"
    tape.write_text(run(oracle, "reference"))
    replay = replay_reference(issuer, here / "CapacityReference.lean", source, tape)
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
