"""Renaming an imported writer outcome transfers the whole selected duty."""
from pathlib import Path
import tempfile
import unittest

from core.tests.integration.reference_cases import Call, check_calls
from surface.tests.envelope_cases import CORE, WRITER, rows, writer
from surface.tools.native_frontend import Diagnostic, request

SOURCE = WRITER / "owning-candidate.vive"
CALL = "return settle(move report, post, gate)?"


class IncomingOwningSums(unittest.TestCase):
    def test_moved_local_selects_the_same_terminal(self):
        source = SOURCE.read_text().replace(CALL, "kept := move report\n          return settle(move kept, post, gate)?")
        with tempfile.TemporaryDirectory() as directory:
            entry = Path(directory) / SOURCE.name
            entry.write_text(source)
            for row in rows(writer.OWNERS):
                model = writer.scripted_writer(row["actions"], **row["model_flags"])
                entry.with_name("writer.vive").write_text("\n".join(model) + "\n")
                reply = row["expected_reference"]
                value = reply["words"][0] if reply["ok"] else None
                check_calls(entry, [Call("surface_export", tuple(row["inputs"]), value)], CORE)

    def test_a_single_move_and_the_correct_terminal_are_required(self):
        source = SOURCE.read_text()
        for old, new, reason in [
            (CALL, "return settle(report, post, gate)?", "Pass 'move report'"),
            (CALL, "kept := move report\n          " + CALL, "not definitely live"),
            (CALL, "prior := settle(move report, post, gate)?\n          " + CALL, "not definitely live"),
            ("finish_dirty(move", "finish_clean(move", "expected w.Clean, found w.Dirty"),
            ("return finish_unknown(move owner, post, gate)?", "return 0", "must be vacant"),
        ]:
            with self.subTest(reason=reason), self.assertRaisesRegex(Diagnostic, reason):
                request("check", path=SOURCE, source=source.replace(old, new))


if __name__ == "__main__":
    unittest.main()
