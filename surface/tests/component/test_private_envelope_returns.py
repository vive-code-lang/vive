"""A local helper may return a delivery while preserving its selected obligation."""
import unittest

from core.tests.integration.reference_cases import Call, check_calls
from surface.tests.envelope_cases import CORE, PRIVATE, tickets
from surface.tools.native_frontend import Diagnostic, request

SOURCE = PRIVATE / "receive.vive"


class PrivateEnvelopeReturns(unittest.TestCase):
    def test_direct_and_nested_calls_transfer_the_selected_ticket(self):
        calls = [Call(entry, tuple(row["inputs"]), row["expected_reference"]["words"] or None)
                 for entry, row in tickets()]
        calls.extend([
            Call("receive", (1, 42, 0, 0), [0, 7], deny=0, attempts=1, owners=0),
            Call("receive", (1, 42, 0, 1), None, attempts=1, owners=1),
        ])
        check_calls(SOURCE, calls, CORE)

    def test_returning_a_delivery_cannot_copy_or_abandon_it(self):
        source = SOURCE.read_text()
        for old, new, reason in [
            ("return move held", "return held", "does not permit copying"),
            ("    invoke discard(held) either", "", "must be vacant"),
            ("observe(move returned, n, caller)", "observe(move held, n, caller)", "not definitely live"),
            ("return middle(move held, leaf, wrapper)", "return relay(move held, leaf, wrapper)", "expects 2 inputs"),
        ]:
            with self.subTest(reason=reason), self.assertRaisesRegex(Diagnostic, reason):
                request("check", path=SOURCE, source=source.replace(old, new))


if __name__ == "__main__":
    unittest.main()
