"""Stored errors publish a payload. Invocation refusal publishes neither field."""
import json
import unittest

from surface.tests.fixtures.word_observers import CORE, run
from surface.tests.results.replay import HERE, check
from surface.tools.native_frontend import Diagnostic, request

SOURCE = HERE / "returned.vive"


class ResultSourceContracts(unittest.TestCase):
    def test_returned_forwarded_and_matched_payloads(self):
        for suite in ("returned", "forwarded", "matched"):
            with self.subTest(suite=suite):
                check(suite)

    def test_both_payload_types_keep_their_declared_bounds(self):
        report = json.loads(run(CORE / ".lake/build/bin/declarations", "--within", SOURCE))
        narrow = next(p for p in report["procedures"] if p["name"] == "narrow")
        result = narrow["formals"][-1]
        self.assertTrue(result["ok"])
        self.assertFalse(result["err"])
        value, error = result["ty"]["arguments"]
        self.assertEqual((value["name"], value["bounds"]), ("Small", [0, 3]))
        self.assertEqual((error["name"], error["bounds"]), ("Error", [20, 21]))

    def test_payload_checks_and_mandatory_result(self):
        source = SOURCE.read_text()
        for extra, reason in [
            ("fn bad():Answer => Ok()", "expects 1 field"),
            ("fn bad():Answer => Err(20, 21)", "expects 1 field"),
            ("fn bad():Answer => Ok(true)", "expects N"),
            ("fn bad():Answer => Err(0)", "outside range"),
            ("fn bad(code:Error):Answer => Ok(code)", "expects N"),
            ("fn bad(n:N):Result<N,Missing> => Ok(n)", "unknown record 'Missing'"),
            ("fn bad(n:N):Answer\n  if n == 0 return Ok(0)", "result of type Result<N,Error> is not definitely live"),
        ]:
            with self.subTest(extra=extra), self.assertRaisesRegex(Diagnostic, reason):
                request("check", path=SOURCE, source=source + extra + "\n")

    def test_scalar_procedure_names_and_variant_constructors_are_distinct(self):
        source = """import returned (N, Answer)
fn Ok(n:N):N => n + 1
fn Err(n:N):N => n + 1
pub fn named(n:N):Answer => Answer.Ok(Ok(Err(n)?)?)
"""
        reply = request("run", path=HERE / "named.vive", source=source, entry="named", inputs=[1])
        self.assertEqual(reply["observation"], {"status": "ok", "result": {"tag": "Ok", "payload": [3]}})


if __name__ == "__main__":
    unittest.main()
