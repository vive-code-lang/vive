"""An imported helper returns a sealed owner without granting construction rights."""
import json
from pathlib import Path
import tempfile
import unittest

from core.tests.integration.reference_cases import Call, check_calls
from surface.tests.envelope_cases import CORE, PUBLIC, run, scripts
from surface.tools.native_frontend import Diagnostic, request

SOURCE = PUBLIC / "client.vive"


class PublicEnvelopeReturns(unittest.TestCase):
    def test_direct_and_returned_calls_use_the_same_terminal(self):
        with tempfile.TemporaryDirectory() as directory:
            for source, cases in scripts(Path(directory)):
                calls = [Call(entry, tuple(row["inputs"]),
                              row["expected"]["words"][0] if row["expected"]["native_ok"] else None)
                         for entry, row in cases]
                check_calls(source, calls, CORE)

    def test_imported_and_local_relay_share_the_exact_nominal_and_exit_roles(self):
        metadata = json.loads(run(CORE / ".lake/build/bin/declarations", "--within", SOURCE))
        signatures = {proc["name"]: proc["formals"] for proc in metadata["procedures"]}
        owner, _, result = signatures["local_relay"]
        self.assertEqual(signatures["p.relay"], signatures["local_relay"])
        self.assertEqual(owner["ty"], result["ty"])
        self.assertEqual([f["ok"] for f in (owner, result)], [False, True])
        self.assertFalse(owner["err"] or result["err"])

    def test_return_authority_preserves_privacy_and_identity(self):
        with self.assertRaisesRegex(Diagnostic, "does not export 'local_relay'"):
            request("check", path=PUBLIC / "outsider.vive", source='import "client.vive" (local_relay)\n')
        for body, reason in [
            ("fn bad(take owner:w.Clean):WriteState => w.WriteState.Cleaned(move owner)", "private to its module"),
            ("sealed variant Other = Cleaned clean:w.Clean | DirtyLeft dirty:w.Dirty code:Code | "
             "NoReceipt uncertain:w.Uncertain code:Code\nfn bad(take box:Other):WriteState => p.relay(move box, 0)?",
             "expected WriteState, found Other"),
        ]:
            with self.subTest(reason=reason), self.assertRaisesRegex(Diagnostic, reason):
                request("check", path=SOURCE, source=SOURCE.read_text() + "\n" + body + "\n")

    def test_mode_errors_name_nested_imports_and_whole_type_aliases(self):
        base = "import std.result (Result)\n" + SOURCE.read_text()
        for ty, declaration in [
            ("Result<WriteState,Code>", ""),
            ("Report", "type Report = Result<WriteState,Code>\n"),
        ]:
            source = (base + declaration + f"fn pass(take held:{ty}):{ty} => move held\n"
                      f"fn bad(take item:{ty}):{ty} => pass(item)?\n")
            with self.subTest(ty=ty), self.assertRaisesRegex(Diagnostic, f"take held:{ty}.*Pass 'move item'"):
                request("check", path=SOURCE, source=source)

    def test_a_later_argument_can_refuse_before_the_owner_moves(self):
        source = SOURCE.read_text()
        for old, new, reason in [
            ("      invoke p.discard(returned) either", "", "different ownership states"),
            ("p.finish(move returned, 0, post)", "p.finish(move report, 0, post)", "not definitely live"),
            ("p.relay(move report, gate)", "p.relay(report, gate)", "take report:WriteState.*Pass 'move report'"),
        ]:
            with self.subTest(reason=reason), self.assertRaisesRegex(Diagnostic, reason):
                request("check", path=SOURCE, source=source.replace(old, new))


if __name__ == "__main__":
    unittest.main()
