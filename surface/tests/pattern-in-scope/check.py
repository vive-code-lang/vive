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


def callbacks(control):
    """Model the replies for a single read. The native observer checks the actual event order."""
    opened = f"fail {control['open_code']}" if control["open_refused"] else "return Reader(1), 0"
    read = f"fail {control['read_code']}" if control["read_error_at"] else f"return {control['bytes'][0]}"
    close = ("fail " if control["close_refused"] else "return ") + str(control["close_code"])
    return f"""pub resource Reader handle:word

pub fn open_reader() -> owner:Reader, data:word ! data
  {opened}

pub fn read_reader(edit owner:Reader) -> data:word ! data
  {read}

pub fn close_reader(take owner:Reader) -> data:word ! data
  unpack owner _
  {close}
"""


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


def observe(imports, call, payload="word(value)"):
    # The saved observer takes three words and compares three pointer results.
    return f'''{imports}

pub fn observed(arg spare policy:word) -> tag primary secondary:word
  match {call}?
    Ok(value) => return 0, {payload}, 0
    Err(code) => return 1, word(code), 0
'''


def adapter(directory, form, arg, policy):
    path = os.path.relpath(HERE, directory)
    imports = f'import "{path}/readers.vive" ({form})\nimport "{path}/provider.vive" (Code, Wide)'
    replace = "true" if policy == "replace" else "false"
    value = "if value then 1 else 0" if form == "bool_payload" else "word(value)"
    return observe(imports, f"{form}({arg}, {replace})", value)


def build(directory, adapter_text):
    source, unit, binary = (directory / name for name in ("driver.vive", "unit.c", "probe"))
    source.write_text(adapter_text)
    unit.write_bytes(subprocess.check_output([CORE / ".lake/build/bin/nativeC", "export", source,
                                             "observed", "vive_loop", "--trust-foreign-module", PROVIDER]))
    subprocess.run([os.environ.get("CC", "cc"), "-O2", "-std=c11", "-I", CORE / "runtime",
                    "-DVIVE_OBSERVER_REPORT", unit, OBSERVER, "-o", binary], check=True)
    return binary


def check(directory):
    count = 0
    for (form, arg), rows in groups().items():
        for policy in ("keep", "replace"):
            binary = build(directory, adapter(directory, form, arg, policy))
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
