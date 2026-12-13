"""Changing cleanup policy preserves the public type and changes the outcome."""
from pathlib import Path
import tempfile
import unittest

from surface.tools import context
from surface.tools.authored_source import Graph
from surface.tools.native_frontend import Diagnostic, request

KEEP = Path(__file__).resolve().parents[1] / "resources/failure-scope/keep.vive"
REPLACE = """  match settled
    Ok(_) => return prior
    Err(issue) => return Err(Code(word(issue) - 7))"""


class FailureScopeLoader(unittest.TestCase):
    def test_preserving_an_error_still_validates_the_terminal_reply(self):
        for n in (0, 8, 10):
            outcome = request("run", path=KEEP, entry="run", inputs=[n])["observation"]
            if n == 10:
                self.assertEqual(outcome, {"status": "err", "result": None})
            else:
                self.assertEqual(outcome, {"status": "ok", "result": {"tag": "Err", "payload": [3]}})

    def test_replacement_requires_an_explicit_error_conversion(self):
        changed = KEEP.read_text().replace("  return prior", REPLACE)
        with self.assertRaisesRegex(Diagnostic, "expects Code.*type Cleanup"):
            request("check", path=KEEP, source=changed.replace("Code(word(issue) - 7)", "issue"))

    def test_a_prospective_edit_can_change_policy_without_changing_the_signature(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "client.vive"
            source = KEEP.read_text()
            path.write_text(source)
            graph = Graph(path, path.read_bytes())
            before = context.inspect(path, "run", dependencies=True)
            self.assertEqual(before["functions"]["finish"]["parameters"], [["owner", "Box", "take"]])
            changed = source.replace("  return prior", REPLACE)
            outcome = request("run", path=path, source=changed, entry="run", inputs=[8])["observation"]
            self.assertEqual(outcome, {"status": "ok", "result": {"tag": "Err", "payload": [1]}})
            self.assertEqual(path.read_text(), source)
            path.write_text(changed)
            with self.assertRaises(Diagnostic) as error:
                graph.selection("run")
            self.assertEqual(error.exception.code, "S_STALE")
            after = context.inspect(path, "run", dependencies=True)
            self.assertNotEqual(before["revision"], after["revision"])
            self.assertEqual(before["functions"]["run"]["header"], after["functions"]["run"]["header"])
