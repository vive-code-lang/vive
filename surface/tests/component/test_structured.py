"""Copyable variants preserve their selected payload and lexical constructor context."""
from pathlib import Path
import tempfile
import unittest

from surface.tests.fixtures.word_observers import check_words
from surface.tests.structured.replay import CLIENT, SOURCE, cases, changes
from surface.tools.native_frontend import Diagnostic, request


class StructuredContracts(unittest.TestCase):
    def test_separate_operation_and_cleanup_results(self):
        check_words(CLIENT, cases())
        with tempfile.TemporaryDirectory() as directory:
            for source, rows in changes(Path(directory)):
                check_words(source, rows)

    def test_invoke_selects_a_procedure_even_when_a_case_has_the_same_name(self):
        source = SOURCE.read_text() + """
variant Test = Empty | Count n:Data derive copy forget
fn Count(n:Data):Test => Empty()
pub fn direct(n:Data):Test
  return Test.Count(n)
pub fn qualified(n:Data):Test => Test.Count(n)
pub fn typed(n:Data):Test
  value:Test := Test.Count(n)
  return value
pub fn inferred(n:Data):Test
  value := Count(n)
  return value
pub fn invoked(n:Data):Test
  invoke Count(n, value)?
  return value
"""
        for name in ("direct", "qualified", "typed", "inferred", "invoked"):
            wanted = ({"tag": "Empty", "payload": []} if name in ("inferred", "invoked")
                      else {"tag": "Count", "payload": [3]})
            with self.subTest(entry=name):
                reply = request("run", path=SOURCE, source=source, entry=name, inputs=[3])
                self.assertEqual(reply["observation"], {"status": "ok", "result": wanted})

    def test_recursive_calls_can_return_a_wide_nested_outcome(self):
        source = SOURCE.read_text() + """
pub variant Row = Item a b c:Data result:Result<Data,Data> derive copy forget
fn make(n:Data):Row
  if n == 0 return Item(1, 2, 3, Ok(4))
  return make(n - 1)
pub fn score(val row:Row):Data
  match row
    Item(_, _, third, result) =>
      match result
        Ok(value) => return third + value
        Err(_) => return 0
pub fn run(n:Data):Data => score(make(n))
"""
        reply = request("run", path=SOURCE, source=source, entry="run", inputs=[3])
        self.assertEqual(reply["observation"], {"status": "ok", "result": 7})

    def test_layout_identity_and_pattern_scopes(self):
        source = SOURCE.read_text()
        for extra, reason in [
            ("variant Duplicate = A | A", "duplicate case"),
            ("variant Cycle = A item:Cycle", "cyclic record layout"),
            ("variant Unknown = Have x:Missing", "unknown record"),
            ("variant Same = Ready | Failed first:Data last:Data derive copy forget\n"
             "fn bad(s:Same):Signal => s", "expected Signal, found Same"),
            ("fn bad():Signal => Failed(1)", "expects 2 fields"),
            ("fn bad():Signal => Failed(1, 64)", "outside range"),
            ("fn bad(val s:Signal):Data\n  match s\n    Ready => return 0", "missing Signal arm 'Failed'"),
            ("fn bad(val s:Signal):Data\n  match s\n    Ready => return 0\n    Failed(a,a) => return a",
             "duplicate local"),
            ("fn bad(val s:Signal):Data\n  match s\n    Ready => return 0\n"
             "    Failed(a,b) => return a\n  return b", "unknown place 'b'"),
        ]:
            with self.subTest(extra=extra), self.assertRaisesRegex(Diagnostic, reason):
                request("check", path=SOURCE, source=source + extra + "\n")


if __name__ == "__main__":
    unittest.main()
