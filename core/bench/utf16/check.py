"""Compare UTF-16 decoding, encoding and iterator custody against Rust."""
import itertools
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from host_oracle import rust_profiles

CASES = [
    (), (0,), (65,), (0x7ff,), (0x800,), (0xd7ff,), (0xe000,), (0xd800,), (0xdfff,),
    (0xd800, 65), (0xdbff, 0xdfff), (0xd800, 0xd801, 0xdc00), (65, 0xdc00, 66),
    (0xd83d, 0xde00, 0xd800, 65), (0x800, 0x801, 0x802, 0x803), (65536,), ((1 << 64) - 1,),
]


def qualify(issuer, output):
    output.mkdir()
    bins = issuer / ".lake/build/bin"
    source = HERE / "samples.vive"
    cc, rustc = os.getenv("CC", "clang"), os.getenv("RUSTC", "rustc")
    (output / "check.txt").write_bytes(subprocess.check_output([bins / "vive", "check", source]))
    for procedure, symbol, filename in (("utf16_sample", "vive_utf16_sample", "unit.c"),
                                       ("scalar_wire", "vive_scalar_wire", "scalar.c")):
        code = subprocess.check_output([bins / "nativeC", "export", source, procedure, symbol])
        (output / filename).write_bytes(code)
    profiles = rust_profiles(output, HERE / "stock.rs", [HERE / "bridge.c", output / "scalar.c"],
                             [output, issuer / "runtime", HERE.parent / "owned-vector"], cc, rustc)

    refs = []
    for units, lossy in itertools.product(CASES, (0, 1)):
        wanted = int(subprocess.check_output([output / "release/oracle", "oracle", str(lossy), *map(str, units)]))
        words = [len(units), *units, *([0] * (4 - len(units))), lossy]
        actual = json.loads(subprocess.check_output([bins / "nativeC", "reference", source, "utf16_digest",
                                                    *map(str, words), "--fuel", "1000000"]))
        if actual != {"status": "ok", "result": wanted}:
            raise AssertionError((units, lossy, wanted, actual))
        refs.append([units, lossy, actual])
    (output / "reference.json").write_text(json.dumps(refs) + "\n")
    report = dict(source=subprocess.check_output(["git", "-C", HERE, "rev-parse", "HEAD"], text=True).strip(),
                  issuer=subprocess.check_output(["git", "-C", issuer, "rev-parse", "HEAD"], text=True).strip(),
                  rust=subprocess.check_output([rustc, "--version"], text=True).strip(),
                  cc=subprocess.check_output([cc, "--version"], text=True).splitlines()[0],
                  profiles=profiles, references=len(refs))
    (output / "qualification.json").write_text(json.dumps(report, indent=2) + "\n")
    print(report)


if __name__ == "__main__":
    qualify(*(Path(arg).resolve() for arg in sys.argv[1:]))
