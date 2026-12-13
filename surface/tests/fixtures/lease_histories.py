"""Observe physical closes natively and replay provider answers in Reference."""
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[3]
EXAMPLES = ROOT / "surface/spec/examples"
RESOURCES = ROOT / "surface/tests/resources"
STACK = RESOURCES / "stack-four"
BIN = ROOT / "core/.lake/build/bin"
native_args = runpy.run_path(STACK / "model.py")["native_args"]


def reference_provider(replies):
    """Use the provider inputs alone. The native observer opens and closes real files."""
    declarations = []
    closures = ["pub fn stop(handle:word) -> data:word ! data"]
    for number, name in enumerate("abc", 1):
        opening = replies["open_" + name]
        declarations.append(f"pub fn open_{name}() -> handle data:word ! data")
        declarations.append(f"  fail {opening['err']}" if "err" in opening else f"  return {number}, 0")
        status, value = next(iter(replies["close_" + name].items()))
        closures.append(f"  if handle == {number}")
        closures.append(f"    {'return' if status == 'ok' else 'fail'} {value}")
    return "\n".join(declarations + closures + ["  fail 63", ""])


def observe_leases(source, entries, domains, rows):
    first, second = domains
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        (work / "client.vive").write_text(source)
        support = work / "support"
        support.mkdir()
        provider = support / "lease-provider.vive"
        for file in ["leases.vive", provider.name]:
            shutil.copy(EXAMPLES / "support" / file, support)

        # The independent C observer has two word outputs and selectors 3 and 4.
        caller = work / "observe.vive"
        wrappers = ["import client"]
        exports = []
        for selector, entry in enumerate(entries, 3):
            wrappers.append(f"""
pub fn observe{selector}(a:client.{first}, b:client.{second}) -> tag payload:word
  match client.{entry}(a, b)?
    Ok(value) => return 0, word(value)
    Err(code) => return 1, word(code)
""")
            exports.extend([f"observe{selector}", f"vive_stack408_run{selector}"])
        caller.write_text("\n".join(wrappers))
        subprocess.run([BIN / "nativeC", "export-many", caller, work, *exports,
                        "--trust-foreign-module", provider], check=True)
        binary = work / "driver"
        subprocess.run([os.environ.get("CC", "clang"), "-std=c11", "-O2", "-pthread",
                        "-I", ROOT / "core/runtime", "-include", STACK / "CALLER.h",
                        "-include", STACK / "PROVIDERS.h", *work.glob("*.c"),
                        STACK / "observer.c", "-o", binary], check=True)
        for row in rows:
            selector = 3 + entries.index(row["entry"])
            args = list(map(str, row["inputs"]))
            native = [binary, str(selector), *args, *native_args(row["provider"])]
            provider.write_text(reference_provider(row["provider"]))
            ref = [BIN / "vive", "run", caller, f"observe{selector}", *args]
            yield row, json.loads(subprocess.check_output(native)), json.loads(subprocess.check_output(ref))
