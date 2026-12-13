"""Stored alternatives, clause scope and owner obligations."""
import json
from pathlib import Path
import tempfile
import unittest

from surface.tools.json_wire import encode
from surface.tools.native_frontend import Diagnostic, request

HERE = Path(__file__).resolve().parents[1] / "pattern-bindings"


class PatternBindings(unittest.TestCase):
    def test_selected_values_and_refusals_survive_relocation(self):
        source = HERE / "wire.vive"
        cases = json.loads((HERE / "cases.json").read_text())["cases"]
        with tempfile.TemporaryDirectory() as tmp:
            exported = Path(tmp) / "unit.vive"
            unit = request("emit-core-export", path=source, entry="run", outputDir=tmp)
            exported.write_text(unit["core"])
            for row in cases:
                value = row["expected"]
                want = {"status": "ok" if value["ok"] else "err",
                        "result": value["words"][0] if value["ok"] else None}
                for path, entry in ((source, "run"), (exported, "run"), (source, "control")):
                    with self.subTest(case=row["id"], entry=entry, path=path.name):
                        got = request("run", path=path, entry=entry, inputs=encode(row["inputs"]))
                        self.assertEqual(got["observation"], want)

    def test_acquired_payload_moves_once_and_stays_in_its_arm(self):
        path = HERE / "owners.vive"
        for count, expected in [(0, 0), (1, 0), (4, 4), (2**64 - 1, 0)]:
            actual = request("run", path=path, entry="run", inputs=encode([count]))
            self.assertEqual(actual["observation"], {"status": "ok", "result": expected})
        source = path.read_text()
        for old, new, reason in [
            ("      drop vec\n", "", "'vec' must be vacant"),
            ("drop vec", "drop vec\n      drop vec", "'vec' is not definitely live"),
            ("drop vec", "again := move item\n      drop vec", "'item' is not definitely live"),
            ("Empty => return 0", "Empty =>\n      again := move item\n      return 0",
             "'item' is not definitely live"),
            ("Retry(_) => return 0", "Retry(_) => return count", "unknown place 'count'"),
        ]:
            with self.subTest(edit=new), self.assertRaisesRegex(Diagnostic, reason):
                request("inspect", path=path, source=source.replace(old, new))

    def test_another_match_cannot_abandon_a_live_owner(self):
        path = HERE / "owners.vive"
        source = "import std.result (Result)\n" + path.read_text().replace("      drop vec", """\
      reply:Result<word,word> := Result.Ok(count)
      match reply
        Err(_) => return 0
        Ok(_) => drop vec""")
        with self.assertRaisesRegex(Diagnostic, "'vec' must be vacant"):
            request("inspect", path=path, source=source)

    def test_long_expression_under_an_imported_alternative(self):
        expression = " + ".join(["x"] * 600)
        source = f"""import program as p
pub fn run(x:p.N):p.N
  absent := p.Read.Err()
  match absent
    Ok(value) => return value
    Err => return {expression}
"""
        for n, status in ((0, "ok"), (1, "err")):
            got = request("run", path=HERE / "client.vive", source=source, entry="run", inputs=[n])
            self.assertEqual(got["observation"]["status"], status)
