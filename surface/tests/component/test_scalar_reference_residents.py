"""A word query can end while the result still borrows a map entry."""
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

from surface.tests.fixtures.core import BIN, collection_rows
from surface.tests.stdlib.native_resource_replay import check_rows, observer_source

ROOT = Path(__file__).resolve().parents[3]
PACKET = ROOT / "surface/tests/resources/scalar-reference-residents"
RUNTIME = ROOT / "core/runtime"


def check(source):
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "query.vive"
        path.write_text(source)
        return subprocess.run([BIN / "vive", "check", path], capture_output=True, text=True)


class ScalarReferenceResidents(unittest.TestCase):
    def test_queries_across_insertion_and_refusal(self):
        cases = json.loads((PACKET / "CASES.json").read_text())["cases"]
        source = PACKET / "lookup.vive"
        rows = collection_rows(source, cases, entry="run")
        for case, row in zip(cases, rows, strict=True):
            with self.subTest(case=case["id"]):
                self.assertEqual(row, case["reference_expected"])

        with tempfile.TemporaryDirectory() as directory:
            work = Path(directory)
            unit = subprocess.check_output([BIN / "nativeC", "export", source, "run", "vive_lookup"])
            (work / "unit.c").write_bytes(unit)
            observer = work / "observer.c"
            observer.write_text(observer_source("vive_lookup", 4))
            binary = work / "lookup"
            subprocess.run([os.environ.get("CC", "cc"), "-std=c11", "-O2", "-I", RUNTIME,
                            observer, "-o", binary], check=True)
            tape = "".join(" ".join(map(str, [*row["inputs"], row["deny_allocation"]])) + "\n" for row in cases)
            actual = subprocess.check_output([binary], input=tape, text=True)
            check_rows(actual, cases, [row["expected"] for row in cases], "native")

    def test_key_reference_must_close_before_its_home(self):
        def control(name):
            # Preserve the paired Core bodies. Their first line used an unquoted path.
            _, body = (PACKET / name).read_text().split("\n", 1)
            return check("import std.map (Map as HashMap, get as map_get)\n" + body)

        good = control("Core-control-fixed.vive")
        self.assertEqual(good.returncode, 0, good.stderr)
        early = control("Core-early-key-home-fixed.vive")
        self.assertNotEqual(early.returncode, 0)
        self.assertIn("'key_home' has a live read span or reference", early.stderr)
        self.assertIn("Finish using 'query'", early.stderr)

    def test_result_borrows_map_and_key_matches_its_element_type(self):
        for key, parent, message in [
            ("word", "key", "must derive from 'key'"),
            ("u8", "table", "matches both 'word' and 'u8'"),
        ]:
            with self.subTest(key=key, parent=parent):
                result = check(f"""import std.map as h
pub fn wrong(key:&{key}, table:&h.Map<word,word>) -> item:&word@{parent}
  return h.get(table, key)?
""")
                self.assertNotEqual(result.returncode, 0)
                self.assertIn(message, result.stderr)
