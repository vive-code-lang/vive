"""A cleanup result may be ignored only if it leaves no new owner behind."""
import json
import os
from pathlib import Path
import tempfile
import unittest

from core.tests.integration.reference_cases import Call, check_calls
from surface.tests.fixtures.word_observers import CORE, run
from surface.tools.native_frontend import Diagnostic, request

HERE = CORE.parent / "surface/tests/resources/finalizer-owned-results"
SOURCE = HERE / "settle.vive"
CASES = {r["id"]: r for r in json.loads((HERE / "CASES.json").read_text())["cases"]}
ENTRIES = {"ordinary-repack": "ordinary", "copyable-nonzero-payload": "nonzero"}


class FinalizerOwnedResults(unittest.TestCase):
    def test_both_exits_require_settlement_of_a_returned_owner(self):
        original = SOURCE.read_text()
        for call in ("repack_ok(held, returned, why)", "repack_error(held, done, returned)"):
            with self.subTest(call=call), self.assertRaisesRegex(Diagnostic, "must be vacant"):
                request("check", path=SOURCE, source=original.replace("good_stop(held, ignored)", call))

    def test_refusal_can_transfer_the_original_handle_to_a_fresh_slot(self):
        check_calls(SOURCE, [Call("recover", (), 100)], CORE)

    def test_explicit_repack_and_scalar_cleanup_payload(self):
        with tempfile.TemporaryDirectory() as directory:
            work = Path(directory)
            for packet, entry in ENTRIES.items():
                rows = CASES[packet]["future_Reference_literals"]
                check_calls(SOURCE, [Call(entry, tuple(r["inputs"]), r["words"] or None) for r in rows], CORE)
                worker, client = work / "worker.c", work / "check"
                worker.write_text(run(CORE / ".lake/build/bin/nativeC", "export", SOURCE, entry, "vive_fin_run"))
                run(os.environ.get("CC", "cc"), "-std=c11", "-O2", "-I", CORE / "runtime",
                    worker, HERE / "host.c", "-o", client)
                for row in rows:
                    observed = json.loads(run(client, *row["inputs"]))
                    self.assertEqual(observed, dict(ok=row["ok"], words=row["words"],
                                                   raw_words=row["words"] if row["ok"] else [987654321, 123456789]))


if __name__ == "__main__":
    unittest.main()
