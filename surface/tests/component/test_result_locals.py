"""A copyable Result carries its original tag and a snapshot of its payload."""
import unittest

from surface.tests.results.replay import HERE, check
from surface.tools.native_frontend import Diagnostic, request

SOURCE = HERE / "returned.vive"


class ResultLocalContracts(unittest.TestCase):
    def test_copy_assignment_arm_snapshots_and_zero_payloads(self):
        for name in ("locals", "local_holdouts", "changes"):
            with self.subTest(suite=name):
                check(name)

    def test_the_destination_and_formal_supply_constructor_context(self):
        source = SOURCE.read_text() + """fn same(r:Answer):Answer => r
pub fn changed(n:N):Answer
  r := route(n)?
  r = same(Ok(7))?
  return r
"""
        reply = request("run", path=SOURCE, source=source, entry="changed", inputs=[0])
        self.assertEqual(reply["observation"], {"status": "ok", "result": {"tag": "Ok", "payload": [7]}})

    def test_enclosing_scope_and_payload_identity_survive_assignment(self):
        prefix = SOURCE.read_text() + "domain Other = 0..=10\n"
        for fragment, reason in [
            ("fn bad()\n  r := Err(0)", "annotate the destination"),
            ("fn bad()\n  r:Answer := Ok(1)\n  r = Err(0)", "outside range"),
            ("fn bad(n:N):Answer\n  r := route(n)?\n  r := route(n)?\n  return r", "duplicate local"),
            ("fn bad(n:N):Answer\n  if n > 0\n    r := route(n)?\n  return r", "unknown place 'r'"),
            ("fn bad(n:N):Result<Other,Error> => route(n)?", "Result<Other,Error>.*Result<N,Error>"),
            ("fn bad(n:N):Answer\n  r := route(n)?\n  r = Ok(Other(n))\n  return r", "expected N, found Other"),
        ]:
            with self.subTest(fragment=fragment), self.assertRaisesRegex(Diagnostic, reason):
                request("check", path=SOURCE, source=prefix + fragment + "\n")


if __name__ == "__main__":
    unittest.main()
