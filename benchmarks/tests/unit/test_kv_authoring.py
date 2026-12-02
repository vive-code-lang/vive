"""Exercise integration and accounting without requesting model turns."""
from pathlib import Path
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from benchmarks.studies.kv_authoring import run


class TeamTrial(unittest.TestCase):
    def test_failed_teammate_repair_and_review_share_one_budget(self):
        path = "wire/wire.vive"
        edit = dict(path=path, before="module wire;", after="module wire; // proposal")

        def submit(args, role, source, feedback, directory):
            if role == "review":
                answer = dict(findings=[])
            elif role == "repair":
                self.assertIn(edit["after"], source[path])
                self.assertIn("storage does not own", feedback)
                answer = dict(edits=[], handoff="")
            else:
                answer = dict(edits=[edit], handoff="")
            return dict(role=role, answer=answer, tokens=10, seconds=1)

        with tempfile.TemporaryDirectory() as temp, patch.object(run, "ask", submit), \
                patch.object(run, "grade", return_value={}):
            d = Path(temp)
            row = run.trial(SimpleNamespace(tokens=35), "vive", 2, d/"trial", d/"cache", None)
        self.assertEqual(row["rounds"], ["edit", "pass"])
        self.assertEqual(row["total"]["tokens"], 40)
        self.assertTrue(row["oracle_pass"])
        self.assertFalse(row["accepted"])
