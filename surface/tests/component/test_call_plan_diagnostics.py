"""Diagnostics retain the authored call and its result roles."""
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from surface.tools.native_frontend import Diagnostic, request

ROOT = Path(__file__).resolve().parents[3]
FIXTURE = ROOT / "surface/tests/build/call-planning/source.vive"


class CallPlanDiagnostics(unittest.TestCase):
    def test_propagating_calls_and_local_refusal_tests(self):
        def program(statement):
            return f"""fn deny(n:word)
  guard n == 0
fn put(edit dst:word, value:word)
  dst = value
pub fn run():word
  n := 7
  on fail return 9
  {statement}
  return n
"""

        for statement, expected in (("deny(1)", 9), ("invoke deny(1)?", 9),
                                    ("if !try deny(1) return 3", 3), ("put(edit n, u8(1))", 1)):
            result = request("run", path="app.vive", source=program(statement), entry="run")
            self.assertEqual(result["observation"]["result"], expected)
        for statement in ("deny(1)??", "put(edit n, u8(1)?)", "if try invoke deny(1)? return 3"):
            with self.assertRaises(Diagnostic) as error:
                request("check", path="app.vive", source=program(statement))
            self.assertIn("refusal", error.exception.message)
            self.assertEqual(error.exception.token.column, 3 + statement.index("?"))

    def test_ignored_owner_names_the_call_and_result(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "provider.vive").write_text("""pub resource Ticket id:word
pub fn reserve(n:word):Ticket => Ticket(n)
pub fn allocate(n:word) -> first:word lease:Ticket
  return n, Ticket(n)
signature Offer(take key:Ticket)
pub fn pass(..offer:Offer) -> offer.key
  return move offer.key
""")
            source = root / "caller.vive"
            for statement, label in [
                ("depot.reserve(n)", "result of 'depot.reserve'"),
                ("if try depot.allocate(n) return 1", "result 'lease' of 'depot.allocate'"),
                ("key := depot.reserve(n)\n  depot.pass(move key)", "result 'offer.key' of 'depot.pass'"),
            ]:
                source.write_text(f"""import "provider.vive" as depot
pub fn caller(n:word):word
  {statement}
  return n
""")
                with self.assertRaises(Diagnostic) as error:
                    request("check", path=source)
                self.assertIn(f"Bind the {label}", error.exception.message)

    def test_shared_calls_map_to_the_two_authored_operands(self):
        lines = FIXTURE.read_text().splitlines()
        row = next(line for line in lines if line.startswith("fn d8("))
        columns = [row.index("d7(") + 1, row.rindex("d7(") + 1]
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "unit.vive"
            source_map = Path(directory) / "unit.map.json"
            subprocess.run([ROOT / "surface/vive", "emit-core", FIXTURE, "--entry", "deep8", "--inputs", "0",
                            "--output", output, "--map", source_map], check=True)
            unit = output.read_text().splitlines()
            mapped = json.loads(source_map.read_text())
            calls = [r for r in mapped["mappings"] if unit[r["core_line"] - 1].strip().startswith("call d7 ")]
            self.assertEqual([(r["source"], r["line"], r["column"]) for r in calls],
                             [(str(FIXTURE), lines.index(row) + 1, col) for col in columns])
            run = request("run", path=output, entry=mapped["core_entry"], inputs=[])
            self.assertEqual(run["observation"], {"status": "ok", "result": 256})


if __name__ == "__main__":
    unittest.main()
