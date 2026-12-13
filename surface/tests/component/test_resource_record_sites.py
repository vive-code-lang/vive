"""Replay physical close order and refusal values for the checked match programs."""
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import tempfile
import unittest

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


class ResourceRecordSites(unittest.TestCase):
    def replay(self, packet, example, entries, first="Flow"):
        rows = json.loads((RESOURCES / packet / "CASES.json").read_text())["rows"]
        with tempfile.TemporaryDirectory() as directory:
            work = Path(directory)
            shutil.copy(EXAMPLES / (example + ".vive"), work)
            support = work / "support"
            support.mkdir()
            provider = support / "lease-provider.vive"
            for file in ["leases.vive", provider.name]:
                shutil.copy(EXAMPLES / "support" / file, support)

            # Preserve the existing observer's two word outputs and selectors 3 and 4.
            caller = work / "observe.vive"
            source = [f'import "{example}.vive" as client']
            exports = []
            for selector, entry in enumerate(entries, 3):
                source.append(f"""
pub fn observe{selector}(flow:client.{first}, gate:client.Gate) -> tag payload:word
  match client.{entry}(flow, gate)?
    Ok(value) => return 0, word(value)
    Err(code) => return 1, word(code)
""")
                exports.extend([f"observe{selector}", f"vive_stack408_run{selector}"])
            caller.write_text("\n".join(source))
            subprocess.run([BIN / "nativeC", "export-many", caller, work, *exports,
                            "--trust-foreign-module", provider], check=True)
            binary = work / "driver"
            subprocess.run([os.environ.get("CC", "clang"), "-std=c11", "-O2", "-pthread",
                            "-I", ROOT / "core/runtime", "-include", STACK / "CALLER.h",
                            "-include", STACK / "PROVIDERS.h", *work.glob("*.c"),
                            STACK / "observer.c", "-o", binary], check=True)

            for row in rows:
                with self.subTest(case=row["id"]):
                    selector = 3 + entries.index(row["entry"])
                    args = list(map(str, row["inputs"]))
                    native = [binary, str(selector), *args, *native_args(row["provider"])]
                    self.assertEqual(json.loads(subprocess.check_output(native)), row["native"])
                    provider.write_text(reference_provider(row["provider"]))
                    ref = [BIN / "vive", "run", caller, f"observe{selector}", *args]
                    expected = row["reference"]
                    self.assertEqual(json.loads(subprocess.check_output(ref)), {
                        "status": "ok" if expected["ok"] else "err",
                        "result": expected["words"] or None,
                    })

    def test_settled_lease_cannot_be_consumed_again(self):
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / "both.vive"
            source.write_text("""resource Lease number:word
fn finish(take owner:Lease)
  unpack owner number

pub fn both()
  held := Lease(1)
  finish(move held)?
  finish(move held)?
""")
            result = subprocess.run([BIN / "vive", "check", source], capture_output=True, text=True)
            self.assertEqual(result.returncode, 1)
            self.assertIn("'held' is not definitely live", result.stderr)

    def test_matched_record_is_a_snapshot_until_close(self):
        self.replay("record-match-sites", "resource-record-site", ["run", "run"], "Gate")

    def test_refusal_closes_only_outstanding_owners(self):
        self.replay("ordinary-duty-matches", "ordinary-duty-matches", ["run2", "run3"])

    def test_cleanup_errors_keep_or_replace_the_selected_error(self):
        self.replay("scoped-duty-matches", "scoped-duty-matches", ["run_keep", "run_replace"])


if __name__ == "__main__":
    unittest.main()
