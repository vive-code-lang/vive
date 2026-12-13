"""Copy vector entries in local and imported scopes before editing their parent."""
import json
from pathlib import Path
import unittest

from surface.tests.fixtures.word_resources import check_source, word_histories
from surface.tools.native_frontend import Diagnostic, request

RESOURCES = Path(__file__).resolve().parents[1] / "resources"
PACKET = RESOURCES / "resident-word-loans"
SOURCE = PACKET / "history.vive"


class WordLoans(unittest.TestCase):
    def test_vector_queries_and_copied_results(self):
        for name, entry in [
            ("word-loans", "local"),
            ("word-modules", "imported"),
            ("word-loops", "prefix"),
            ("word-count", "counted"),
            ("record-returns", "records"),
            ("copied-returns", "search"),
            ("copied-returns/guard", "conditional"),
        ]:
            with self.subTest(packet=name):
                word_histories(self, SOURCE, RESOURCES / ("resident-" + name), entry)

    def test_child_must_close_before_its_view_and_parent(self):
        controls = PACKET / "core"
        cases = json.loads((controls / "EXPECTED.json").read_text())["cases"]
        for case in cases:
            with self.subTest(source=case["source"]):
                # Keep the instructions and their locations. Use the current library import.
                source = (controls / case["source"]).read_text().replace(
                    "import ../../../../../core/std/vector_transfer.vive",
                    "import std.vector (Vector, get as vector_get, clear as vector_clear)",
                )
                result = check_source(source)
                self.assertEqual(result.returncode, case["expected_exit"], result.stderr)
                if "message_contains" in case:
                    self.assertIn(case["message_contains"], result.stderr)

    def test_importing_a_copy_helper_keeps_its_private_lender_hidden(self):
        with self.assertRaisesRegex(Diagnostic, "does not export 'resident'"):
            request("check", path=PACKET / "client.vive", source="import cells (resident)\npub fn f():word => 0")

    def test_iteration_holds_the_original_index_and_closes_its_loan_on_each_exit(self):
        source = """import std.vector as v
pub fn run():word
  using vec := v.filled<word>(3, 4)?
  limit := 3
  sum := 0
  for i in 0..limit
    ref := &vec[i]
    limit = 0
    if i == 0 then continue
    if i == 2 then break
    i = 99
    sum += word(ref)
  vec[0] = 9
  return sum + vec[0]
"""
        result = request("run", path="loop.vive", source=source, entry="run")["observation"]
        self.assertEqual(result, {"status": "ok", "result": 13})
        with self.assertRaisesRegex(Diagnostic, "unknown place 'ref'"):
            request("check", path="loop.vive", source=source.replace("sum + vec[0]", "sum + word(ref)"))

    def test_nested_payload_copies_values_from_an_editable_parent(self):
        source = """import std.vector as v
pub variant Item = Leaf twice:word active:bool derive copy forget
pub variant Answer = Found item:Item | Empty derive copy forget
fn twice(n:word):word => n * 2
fn project(edit vec:v.Vector<word>):Answer
  item := &vec[0]
  return Answer.Found(Item.Leaf(twice(word(item))?, word(item) != 0))
pub fn run(n:word):Answer
  using vec := v.filled<word>(1, n)?
  answer := project(edit vec)?
  vec[0] = 7
  return answer
"""
        for n in (0, 3):
            row = request("run", path="copy.vive", source=source, entry="run", inputs=[n])["observation"]
            leaf = {"tag": "Leaf", "payload": [2 * n, n != 0]}
            self.assertEqual(row, {"status": "ok", "result": {"tag": "Found", "payload": [leaf]}})
        with self.assertRaisesRegex(Diagnostic, "'vec' must be vacant"):
            request("check", path="copy.vive", source=source.replace("using vec :=", "vec :="))
