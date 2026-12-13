"""Compare typed and inferred matches against the original effect traces."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from core.tests.integration.reference_cases import Call, check_calls

TESTS = Path(__file__).resolve().parents[1]
CORE = TESTS.parents[1] / "core"
EXAMPLES = TESTS.parent / "spec/examples"
TRACE = TESTS / "modules/owning-call-arguments/trace"


class RecordMatches(unittest.TestCase):
    def replay(self, example):
        rows = json.loads((TESTS / example / "CASES.json").read_text())["rows"]
        source = EXAMPLES / (example + ".vive")
        with tempfile.TemporaryDirectory() as directory:
            work = Path(directory)
            worker = work / "worker.c"
            driver = work / "driver"
            for entry in sorted({r["entry"] for r in rows}):
                worker.write_bytes(subprocess.check_output([
                    CORE / ".lake/build/bin/nativeC", "export", source, entry, "vive_match_effect_run",
                    "--trust-foreign-module", EXAMPLES / "support/stamp.vive",
                ]))
                subprocess.run([os.environ.get("CC", "clang"), "-std=c11", "-O2", "-pthread",
                                "-I", CORE / "runtime", "-I", TRACE, "-include", TRACE / "trace.h",
                                worker, TRACE / "trace.c", TESTS / "scalar-match-value/effects/host.c",
                                "-o", driver], check=True)
                for row in rows:
                    if row["entry"] == entry:
                        with self.subTest(case=row["id"]):
                            result = subprocess.check_output([driver, *map(str, row["inputs"])])
                            self.assertEqual(json.loads(result), row["native"])

            # Reference checks values and refusals. The C observer checks tag order.
            shutil.copy(source, work)
            (work / "support").mkdir()
            shutil.copy(EXAMPLES / "support/fields.vive", work / "support")
            (work / "support/stamp.vive").write_text("pub fn stamp(tag:word) -> data:word ! data\n  return 0\n")
            calls = [Call(r["entry"], tuple(r["inputs"]),
                          r["reference"]["words"][0] if r["reference"]["ok"] else None) for r in rows]
            check_calls(work / source.name, calls, CORE)

    def test_typed_snapshot(self):
        self.replay("record-match-value")

    def test_inferred_snapshot(self):
        self.replay("match-result-inference")


if __name__ == "__main__":
    unittest.main()
