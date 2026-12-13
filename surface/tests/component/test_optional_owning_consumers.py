"""Empty and denied alternatives preserve the same custody as a granted ticket."""
from pathlib import Path
import tempfile
import unittest

from core.tests.integration.reference_cases import Call, check_calls
from surface.tests.envelope_cases import CORE, PRIVATE, optional
from surface.tools.native_frontend import Diagnostic, request

SOURCE = PRIVATE / "receive.vive"
CLIENT = """import "provider.vive" as p
pub fn run(mode:p.Mode, n:p.Value, reason:word, later:bool) -> tag payload:word
  held := p.issue(mode, n, reason)?
  if later return p.after(move held, n)?
  return p.before(move held, n)?
"""


class OptionalConsumers(unittest.TestCase):
    def test_checked_increment_before_and_after_selection(self):
        check_calls(SOURCE, [Call(entry, tuple(row["inputs"]), row["expected_reference"]["words"] or None)
                             for entry, row in optional()], CORE)

    def test_a_public_optional_consumer_leaves_ticket_construction_private(self):
        provider = SOURCE.read_text()
        for declaration in ("domain Mode", "domain Value", "sealed variant Delivery", "fn issue", "fn before", "fn after"):
            provider = provider.replace("\n" + declaration, "\npub " + declaration)
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "client.vive"
            path.with_name("provider.vive").write_text(provider)
            path.write_text(CLIENT)
            check_calls(path, [
                Call("run", (*row["inputs"], 256 if row["bad_scalar"] else 7, row["placement"] == "after"),
                     row["expected_reference"]["words"] or None) for _, row in optional()
            ], CORE)
            for source, reason in [
                (CLIENT.replace("  if later", "  again := held\n  if later"), "does not permit copying"),
                (CLIENT.replace("p.issue(mode, n, reason)?", "p.Delivery.Empty()"), "private to its module"),
                (CLIENT + "\nfn bad(take held:p.Delivery)\n  match held\n"
                          "    Empty => return\n    Granted(_) => return\n    Denied(_) => return\n",
                 "no implicit disposer"),
            ]:
                with self.subTest(reason=reason), self.assertRaisesRegex(Diagnostic, reason):
                    request("check", path=path, source=source)


if __name__ == "__main__":
    unittest.main()
