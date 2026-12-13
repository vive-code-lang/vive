"""Unpack records and compare the independent snapshot and single-evaluation cases."""
from pathlib import Path
import tempfile
import unittest

from surface.tests.records.bindings.check import RECORDS, examples
from surface.tools.json_wire import encode
from surface.tools.native_frontend import Diagnostic, request

BINDINGS = RECORDS / "bindings"


def run(path, inputs, entry="run"):
    return request("run", path=str(path), entry=entry, inputs=encode(inputs))["observation"]


def replay(test, folder):
    with tempfile.TemporaryDirectory() as tmp:
        exported = Path(tmp) / "export.vive"
        for source, rows in [*examples(folder), *examples(folder / "actor")]:
            lowered = request("emit-core-export", path=str(source), entry="run", outputDir=tmp)
            test.assertTrue(lowered["mappings"])
            exported.write_text(lowered["core"])
            for row in rows:
                n, flag = row["inputs"]
                value = row["expected"]["value"]
                expected = {"status": "err" if value is None else "ok", "result": value}
                for path in (source, exported):
                    with test.subTest(case=row["id"], path=path.name):
                        test.assertEqual(run(path, [n, bool(flag)]), expected)


class RecordBindings(unittest.TestCase):
    def test_ordered_fields_nested_copies_and_single_evaluation(self):
        replay(self, BINDINGS)

    def test_unpack_requires_distinct_typed_places_and_consumes_the_record(self):
        prefix = "import shapes (Pair, Bundle, Count)\npub fn run():word\n  row := Pair(1, true)\n"
        probes = [
            ("let left:Count\nunpack row left", "has 2 fields"),
            ("unpack row a a", "duplicate slot in record transfer"),
            ("let left:word\nn := 5\nunpack n left", "is not a record"),
            ("unpack row x y\nunpack row u v", "not definitely live"),
            ("if row.ready\n  unpack row x y\nreturn word(x)", "unknown place 'x'"),
            ("box := Bundle(row, 0)\nlet other:Bundle\nunpack box other _", "expected Pair, found Bundle"),
            ("copy := shapes.hidden(row)?", "shapes.hidden"),
        ]
        for body, reason in probes:
            source = prefix + "  " + body.replace("\n", "\n  ") + "\n  return 0\n"
            with self.subTest(body=body), self.assertRaisesRegex(Diagnostic, reason):
                request("inspect", path=str(BINDINGS / "cases.vive"), source=source)
