"""Replay the selected payload, refusal, and settlement histories."""
import ctypes as c
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

from core.tests.integration.reference_cases import Call, check_calls

TESTS = Path(__file__).resolve().parents[1]
CORE = TESTS.parents[1] / "core"
SOURCE = TESTS / "fixtures/match_results.vive"
Word = c.c_uint64


class Reply(c.Structure):
    _fields_ = [("ok", c.c_bool), ("tag", Word), ("left", Word), ("right", Word)]


def rows(name):
    return json.loads((TESTS / name).read_text())["rows"]


class MatchResults(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        directory = tempfile.TemporaryDirectory()
        cls.addClassCleanup(directory.cleanup)
        work = Path(directory.name)
        names = ["run", "value", "named", "result", "before", "inside", "after"]
        exports = [part for name in names for part in (name, "vive_" + name)]
        subprocess.run([CORE / ".lake/build/bin/nativeC", "export-many", SOURCE, work, *exports,
                        "named", "vive_get_named", "result", "vive_get_result",
                        "--value-root", "vive_get_named", "--value-root", "vive_get_result"], check=True)
        lib = work / "matches.so"
        subprocess.run([os.environ.get("CC", "clang"), "-std=c11", "-O2", "-fPIC", "-shared",
                        "-I", CORE / "runtime", *work.glob("*.c"), "-o", lib], check=True)
        cls.workers = c.CDLL(str(lib))

    def observe(self, entry, args, reference, native, initial):
        outputs = list(map(Word, initial))
        fn = getattr(self.workers, "vive_" + entry)
        fn.restype = c.c_bool
        ok = fn(*map(Word, args), *map(c.byref, outputs))
        self.assertEqual((ok, [w.value for w in outputs]),
                         (native["ok"], native.get("raw_words", native["words"])))
        words = reference["words"]
        result = (words[0] if len(words) == 1 else words) if reference["ok"] else None
        return Call(entry, tuple(args), result)

    def test_selected_record_is_a_snapshot(self):
        calls = []
        for row in rows("outcome-match-value/CASES.json"):
            with self.subTest(case=row["id"]):
                actor, args = row["actor"], row["inputs"]
                scalar = "run" if actor == "named" else "value"
                calls.append(self.observe(scalar, args, row["scalar_reference"], row["scalar_native"], [987654321]))
                calls.append(self.observe(actor, args, row["producer_reference"], row["producer_pointer"],
                                          [987654321, 987654322, 987654323]))
                fn = getattr(self.workers, "vive_get_" + actor)
                fn.restype = Reply
                r = fn(*map(Word, args))
                self.assertEqual({"ok": r.ok, "words": [r.tag, r.left, r.right]}, row["producer_value_root"])
        check_calls(SOURCE, calls, CORE)

    def test_live_and_settled_owner_across_a_scalar_match(self):
        calls = []
        for entry, file in [("before", "unchanged-scalar-match/CASES.json"),
                            ("inside", "independent-scalar-match/CASES.json"),
                            ("after", "unchanged-scalar-match/AFTER-SETTLEMENT-CASES.json")]:
            for row in rows("resources/" + file):
                with self.subTest(case=row["id"]):
                    calls.append(self.observe(entry, row["inputs"], row["expected"], row["native"],
                                              [987654321, 123456789]))
        check_calls(SOURCE, calls, CORE)


if __name__ == "__main__":
    unittest.main()
