"""A cursor transition may return a new owner or retain its input on refusal."""
import json
from pathlib import Path
import tempfile
import unittest

from core.tests.integration.reference_cases import Call, check_calls
from surface.tests.transitions.outcomes.replay import CORE, SOURCE, check_scripts, run, scripts
from surface.tools.native_frontend import Diagnostic, request


class TransitionBindings(unittest.TestCase):
    def test_returned_and_retained_owner_histories(self):
        check_scripts()

    def test_a_reordered_cause_keeps_the_retained_transaction(self):
        with tempfile.TemporaryDirectory() as directory:
            for client, batch in scripts(Path(directory)):
                source = (client.read_text().replace("! txn why:word", "! why:word txn")
                          .replace("fail txn, key", "fail key, txn")
                          .replace("err(owner, raw)", "err(raw, owner)"))
                path = client.with_name("reordered.vive")
                path.write_text(source)
                calls = [Call(entry, tuple(row["inputs"]), row["expected"]["words"] or None)
                         for entry, row in batch if entry != "observe"]
                check_calls(path, calls, CORE)

    def test_both_exits_keep_their_exact_nominal_transition(self):
        report = json.loads(run(CORE / ".lake/build/bin/declarations", "--within", SOURCE))
        frames = {p["name"]: {f["name"]: f for f in p["formals"]} for p in report["procedures"]}
        opened, closed, released = (frames["c." + n + "_cursor"] for n in ("open", "close", "release"))
        self.assertEqual(opened["txn"]["ty"], released["txn"]["ty"])
        self.assertEqual(opened["live"]["ty"], closed["live"]["ty"])
        self.assertEqual(closed["held"]["ty"], released["held"]["ty"])
        self.assertNotEqual(closed["held"]["ty"], closed["live"]["ty"])
        self.assertTrue(opened["txn"]["err"] and closed["held"]["ok"] and closed["held"]["err"])
        self.assertFalse(opened["txn"]["ok"] or closed["live"]["ok"] or closed["live"]["err"])
        self.assertTrue(released["txn"]["ok"] and released["txn"]["err"])

    def test_an_error_owner_must_be_consumed_before_return(self):
        source = SOURCE.read_text()
        call = "return closed(move held, flow, key, true, why)?"
        for old, new, reason in [
            ("err(owner, raw)", "err(raw, owner)", "expected Transaction, found word"),
            (call, call.replace("move held", "move live"), "expected HeldCursor, found LiveCursor"),
            (call, "return Close(Code(why))", "must be vacant"),
            ("    invoke finish(held, ignored) either\n", "", "must be vacant"),
            ("(live, control, held, why)", "(live, control, why, held)", "expected HeldCursor, found word"),
        ]:
            with self.subTest(reason=reason), self.assertRaisesRegex(Diagnostic, reason):
                request("check", path=SOURCE, source=source.replace(old, new))


if __name__ == "__main__":
    unittest.main()
