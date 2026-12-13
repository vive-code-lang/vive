"""A selected owner can authorize a retry or confirmation, never both."""
import json
from pathlib import Path
import tempfile
import unittest

from core.tests.integration.reference_cases import Call, check_calls
from surface.tests.consuming_variant_cases import HERE, scripts
from surface.tests.envelope_cases import CORE, graph, run, writer
from surface.tools.native_frontend import Diagnostic, request

POLICY = HERE / "policy.vive"


class ConsumingVariant(unittest.TestCase):
    def test_writer_histories_cleanup_and_close_error(self):
        with tempfile.TemporaryDirectory() as directory:
            for source, row in scripts(Path(directory)):
                reply = row["expected"]
                expected = reply["words"][0] if reply["native_ok"] else None
                check_calls(source, [Call("run", tuple(row["inputs"]), expected)], CORE)

    def test_resolve_refusal_preserves_the_unknown_owner_for_release(self):
        # 13 marks refused confirmation and release. The three six-bit codes
        # distinguish the original unknown write, the refusal and the terminal.
        actions = {"flush_outcome": {"arm": "NoReceipt", "code": 4},
                   "resolve": {"err": 3}, "release": {"err": 6}}
        expected = 13 * 262144 + 4 * 4096 + 3 * 64 + 6
        with tempfile.TemporaryDirectory() as directory:
            client, provider = graph(Path(directory), HERE, False)
            provider.write_text("\n".join(writer.scripted_writer(actions)) + "\n")
            check_calls(client, [Call("run", (17, 33, 1, 0), expected)], CORE)

    def test_failed_recovery_retains_only_the_original_owner(self):
        metadata = json.loads(run(CORE / ".lake/build/bin/declarations", "--within", POLICY))
        procedures = {p["name"]: p["formals"] for p in metadata["procedures"]}
        for operation, name in (("w.retry_known", "w.Dirty"), ("w.resolve", "w.Uncertain")):
            incoming, clean, code = procedures[operation]
            self.assertEqual(incoming["ty"]["name"], name)
            self.assertEqual(clean["ty"]["name"], "w.Clean")
            self.assertEqual([(f["entry"], f["ok"], f["err"]) for f in (incoming, clean, code)],
                             [(True, False, True), (False, True, False), (False, False, True)])

    def test_equal_handle_layouts_cannot_authorize_replay_or_exchange_phases(self):
        source = POLICY.read_text()
        for old, new, reason in [
            ("w.resolve(move pending)", "w.retry_known(move pending)", "expected w.Dirty, found w.Uncertain"),
            ("w.release_unknown(move pending)", "w.close_clean(move pending)", "expected w.Clean, found w.Uncertain"),
            ("Unknown owner:w.Uncertain", "Unknown owner:w.Dirty", "expected w.Dirty, found w.Uncertain"),
            ("return finish(move selected, confirm)?", "return 0", "must be vacant"),
            ("return finish(move selected, confirm)?", "copy := selected\n          return finish(move copy, confirm)?",
             "does not permit copying"),
            ("invoke w.release_unknown(retained, ignored) either", "", "must be vacant"),
        ]:
            with self.subTest(reason=reason), self.assertRaisesRegex(Diagnostic, reason):
                request("check", path=POLICY, source=source.replace(old, new))

    def test_importing_a_scalar_policy_does_not_expose_its_phase_type_or_helper(self):
        for name in ("Pending", "select"):
            with self.subTest(name=name), self.assertRaisesRegex(Diagnostic, f"does not export '{name}'"):
                request("check", path=HERE / "client.vive", source=f'import "policy.vive" ({name})\n')


if __name__ == "__main__":
    unittest.main()
