"""Taking a dirty handle and taking its sealed outcome have different cleanup duties."""
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from surface.tests.envelope_cases import CONSUMERS, CORE, WRITER, check_scripts, graph, run
from surface.tools.native_frontend import Diagnostic, request

SOURCE = CONSUMERS / "client.vive"


class PublicOwningConsumers(unittest.TestCase):
    def test_both_clients_and_the_narrower_imported_argument(self):
        for narrow in (False, True):
            with self.subTest(narrow=narrow):
                check_scripts(CONSUMERS, narrow)

    def test_reexported_factory_and_forwarded_results_keep_writer_identity(self):
        metadata = json.loads(run(CORE / ".lake/build/bin/declarations", "--within", SOURCE))
        signatures = {proc["name"]: proc["formals"] for proc in metadata["procedures"]}
        self.assertEqual(signatures["p.open_writer"], signatures["w.open_writer"])
        dirty, report = signatures["p.flush"]
        owner, result = signatures["w.flush_outcome"]
        self.assertEqual(dirty["ty"], owner["ty"])
        self.assertEqual(report["ty"], result["ty"])
        self.assertEqual(report["ty"], signatures["p.finish"][0]["ty"])
        self.assertTrue(dirty["entry"] and report["ok"])
        self.assertFalse(dirty["ok"] or dirty["err"] or report["err"])

    def test_resource_modes_stay_closed_across_public_calls(self):
        for body, reason in [
            ("fn bad(take owner:w.Clean):w.WriteState => p.flush(move owner)?", "expected p.Dirty, found w.Clean"),
            ("fn bad(take owner:w.Dirty):w.WriteState => p.flush(owner)?", "Pass 'move owner'"),
            ("fn bad(take owner:w.Dirty):w.WriteState\n"
             "  report := p.flush(move owner)?\n  return p.flush(move owner)?", "not definitely live"),
            ("fn bad(take report:w.WriteState)\n  drop report", "no implicit disposer"),
            ("fn bad(take owner:w.Dirty):w.Dirty => p.flush(move owner)?", "requires p.WriteState"),
        ]:
            with self.subTest(reason=reason), self.assertRaisesRegex(Diagnostic, reason):
                request("check", path=SOURCE, source=SOURCE.read_text() + "\n" + body + "\n")

    def test_same_layout_and_name_from_another_provider_do_not_grant_authority(self):
        with tempfile.TemporaryDirectory() as directory:
            client, provider = graph(Path(directory), CONSUMERS, False)
            shutil.copy(WRITER / "writer.vive", provider)
            client.with_name("twin.vive").write_text("pub resource Dirty handle:word\n")
            source = ('import "twin.vive" as twin\n' + client.read_text()
                      + "\nfn bad(take owner:twin.Dirty):w.WriteState => p.flush(move owner)?\n")
            with self.assertRaisesRegex(Diagnostic, "expected p.Dirty, found twin.Dirty"):
                request("check", path=client, source=source)

    def test_public_callable_resource_has_no_inline_host_representation(self):
        result = subprocess.run([CORE / ".lake/build/bin/nativeC", "export", CONSUMERS / "policy.vive",
                                 "flush", "vive_flush", "--trust-foreign-module", WRITER / "writer.vive"],
                                capture_output=True, text=True)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("no inline host layout", result.stderr)


if __name__ == "__main__":
    unittest.main()
