"""Replay both cleanup policies with the original file observer and literal provider histories."""
from collections import defaultdict
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
CORE = ROOT / "core"
PROVIDER = HERE.parent / "resources/failure-scope/loops/provider.vive"
OBSERVER = ROOT / "surface/authoring/count-resource/observer.c"


def groups():
    groups = defaultdict(list)
    for row in json.loads((HERE / "cases.json").read_text())["cases"]:
        arg = "Wide(Code(arg))" if row["entry"] == "run" else "Wide(arg)"
        for form in ("binding", "matched", "helper"):
            groups[form, arg].append(row)
    for row in json.loads((HERE / "additions/cases.json").read_text())["cases"]:
        form = row["shape"].replace("-", "_")
        arg = {"different_errors": "Wide(arg)", "prefix": "arg == 1"}.get(form, "Code(arg)")
        groups[form, arg].append(row)
    return groups


def adapter(directory, form, arg, policy):
    # The historical observer takes three words and compares three pointer results.
    path = os.path.relpath(HERE, directory)
    policy = "true" if policy == "replace" else "false"
    value = "word(value)"
    if form == "bool_payload":
        value = "if value then 1 else 0"
    return f'''import "{path}/readers.vive" ({form})
import "{path}/provider.vive" (Code, Wide)

pub fn observed(arg spare unused:word) -> tag primary secondary:word
  match {form}({arg}, {policy})?
    Ok(value) => return 0, {value}, 0
    Err(code) => return 1, word(code), 0
'''


def check(directory):
    source, unit, binary = (directory / name for name in ("driver.vive", "unit.c", "probe"))
    native = [CORE / ".lake/build/bin/nativeC", "export", source, "observed", "vive_loop"]
    cc = os.environ.get("CC", "cc")
    count = 0
    for (form, arg), rows in groups().items():
        for policy in ("keep", "replace"):
            source.write_text(adapter(directory, form, arg, policy))
            unit.write_bytes(subprocess.check_output([*native, "--trust-foreign-module", PROVIDER]))
            subprocess.run([cc, "-O2", "-std=c11", "-I", CORE / "runtime", "-DVIVE_OBSERVER_REPORT",
                            unit, OBSERVER, "-o", binary], check=True)
            for row in rows:
                result = json.loads(subprocess.check_output([binary, *map(str, row["native_arguments"])]))
                expected = row["expected"][policy]["native"]
                if result != expected:
                    raise AssertionError((form, policy, row["id"], result, expected))
                count += 1
    print(f"Matched {count} native reader histories under both cleanup policies.")


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        check(Path(tmp))
