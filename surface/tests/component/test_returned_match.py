"""Returning a match evaluates the selected value and respects transfers."""
from pathlib import Path
import unittest

from surface.tests.component.test_match_return_arms import replay
from surface.tests.native import Diagnostic, check
from surface.tools.native_frontend import request

HERE = Path(__file__).resolve().parents[1] / "returned-match"


class ReturnedMatch(unittest.TestCase):
    def test_unselected_arithmetic_cannot_refuse(self):
        replay(self, HERE)

    def test_value_and_payload_arity_are_checked(self):
        source = (HERE / "candidate.vive").read_text()
        with self.assertRaisesRegex(Diagnostic, "binding for each field"):
            check(source.replace("Ok(value) =>", "Ok(value, extra) =>"))
        with self.assertRaisesRegex(Diagnostic, "result expects Out"):
            check(source.replace("Out(value) + Out(mode)", "true"))

    def test_return_skips_the_continuation_after_a_value_match(self):
        source = """pub fn run(stop:bool):word
  selected:word := match stop
    true => return 7
    false => 7
  return selected + 1
"""
        for stop, value in ((True, 7), (False, 8)):
            actual = request("run", path="<source>", source=source, entry="run", inputs=[stop])
            self.assertEqual(actual["observation"], {"status": "ok", "result": value})
