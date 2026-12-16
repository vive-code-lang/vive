"""Replay captured host fields against the independent value and refusal cases."""
import json
from pathlib import Path
import tempfile
import unittest

from surface.tools.json_wire import encode
from surface.tools.native_frontend import Diagnostic, request

HERE = Path(__file__).resolve().parents[1] / "host-fields/captures"


def cases(folder):
    return json.loads((folder / "CASES.json").read_text())


def observe(path, inputs, entry="run", **kwargs):
    return request("run", path=str(path), entry=entry, inputs=encode(inputs), **kwargs)["observation"]


def replay(test, folder, accessor):
    facts = cases(folder)
    source = folder / "candidate.vive"
    with tempfile.TemporaryDirectory() as directory:
        for entry, spec in facts["entries"].items():
            selected, = request("api", path=str(source), entry=entry)["functions"]
            # A capture is local to its worker. Only the store, index and result cross the boundary.
            *inputs, result = [slot for slot in selected["frame"] if ":" in slot]
            test.assertEqual(inputs, ["store:provider.Store", "n:Wide"])
            test.assertIn("?:", result)
            exported = request("emit-core-export", path=str(source), entry=entry, outputDir=directory)
            test.assertTrue(exported["mappings"])
            lines = len(exported["core"].splitlines())
            test.assertTrue(all(1 <= site["core_line"] <= lines for site in exported["mappings"]))
            path = Path(directory) / (entry + ".vive")
            path.write_text(exported["core"])
            routes = [(source, entry), (path, entry), (folder / accessor, entry),
                      (folder / "direct-core.vive", spec["core"])]
            for row in facts["behaviors"]:
                if row["entry"] != entry:
                    continue
                inputs = [row["host"], *row["inputs"]]
                expected = row["expected"]["value"]
                for file, name in routes:
                    with test.subTest(case=row["id"], file=file.name):
                        # The authored Core control takes a word and checks the bound inside the worker.
                        if row["id"] == "I06-source-entry-guard" and name == entry:
                            with test.assertRaisesRegex(Diagnostic, r"outside (?:\w+\.)?Wide \(0\.\.=63\)"):
                                observe(file, inputs, name)
                        else:
                            result = observe(file, inputs, name)
                            test.assertEqual(result, {"status": "err" if expected is None else "ok",
                                                      "result": expected})


class HostCaptures(unittest.TestCase):
    def test_values_and_refusals(self):
        replay(self, HERE, "accessor.vive")

    def test_grouped_field_chain_and_text_slice(self):
        host = cases(HERE)["behaviors"][0]["host"]
        self.assertEqual(observe(HERE / "field-chain.vive", [{"store": host}, 0])["result"], 1)
        for name in ("a\0b", "a"):
            inputs = [{"fields": ["a\0b"], "desc": False}, {"name": name, "desc": True}, 0]
            self.assertIs(observe(HERE / "text-slice.vive", inputs)["result"], name == "a\0b")

    def test_local_copies_and_rebinding_preserve_the_selected_record(self):
        text = """import provider (Store, Row)
fn accept(row:Row):word => row.value
pub fn run(store:Store):word
  view root := store
  if root.child.ready
    view rows := root.rows
    earlier := rows
    view first := earlier[0]
    saved := first
    first = root.child
    return accept(saved)? + first.value
  return 0
"""
        host = cases(HERE)["behaviors"][0]["host"]
        self.assertEqual(observe(HERE / "local.vive", [host], source=text)["result"], 9)

    def test_a_word_cannot_supply_a_host_record(self):
        with self.assertRaisesRegex(Diagnostic, "store expects an object"):
            observe(HERE / "candidate.vive", [0, 0])

    def test_invalid_captures_and_scope(self):
        for body, reason in [
            ("view a := s.child.value\nreturn a", "view binds a host record or slice"),
            ("view a := s.rows\nview a := s.rows\nreturn a[0].value", "duplicate local"),
            ("view a := s.rows[0]\nreturn a[0].value", "requires a checked slice"),
            ("view a := s.rows[0]\nreturn a", "expected word, found Row"),
            ("if s.child.ready\n  view a := s.rows[0]\nreturn a.value", r"unknown place 'a\.value'"),
        ]:
            source = "import provider (Store, Row)\npub fn run(s:Store):word\n  " + body.replace("\n", "\n  ")
            with self.subTest(body=body), self.assertRaisesRegex(Diagnostic, reason):
                request("check", path=str(HERE / "local.vive"), source=source)
