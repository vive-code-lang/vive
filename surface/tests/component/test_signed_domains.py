"""Replay the independent signed inputs through Reference and both native interfaces."""
import json
from pathlib import Path
import tempfile
import unittest

from surface.tests.numeric.exports import NUMERIC, check_exports, workers
from surface.tools.native_frontend import Diagnostic, request

SIGNED = NUMERIC / "signed"


def record(paths, leaves):
    if paths == [[]]:
        return leaves[0]
    fields = {}
    for path, leaf in zip(paths, leaves, strict=True):
        row = fields
        for field in path[:-1]:
            row = row.setdefault(field, {})
        row[path[-1]] = leaf
    return fields


def variant(logical):
    return {"tag": logical["tag"], "payload": logical["payloads"]}


def values(packet, row, name):
    expected = row["expected"]
    if "logical_input" in row:
        return [variant(row["logical_input"])], expected["semantic_value"], 1
    inputs = row["semantic_inputs"]
    if "semantic_value" in expected:
        return inputs, expected["semantic_value"], 1
    layout = packet.get("entry_layouts", {}).get(name)
    if "semantic_leaves" in expected:
        args = record(layout["input_paths"], inputs)
        fields = layout["result_paths"]
        leaves = expected["semantic_leaves"]
        return list(args.values()), record(fields, leaves) if leaves else None, len(fields)
    logical = expected["logical"]
    if layout and "record_fields" in layout:
        fields = [[k] for k, _ in layout["record_fields"]]
        args = [inputs[0], record(fields, inputs[1:])]
        return args, record(fields, logical["leaves"]) if logical else None, len(fields)
    width = layout["result_words"] if layout else packet["layout"][row["result_kind"]]["words"]
    if logical is None:
        return inputs, None, width
    return inputs, logical["scalar"] if "scalar" in logical else variant(logical), width


class SignedDomains(unittest.TestCase):
    def replay(self, source, groups):
        cases = []
        for group, prefix in groups.items():
            packet = json.loads((SIGNED / group / "CASES.json").read_text())
            for row in packet["cases"]:
                name = row.get("entry", packet.get("entry"))
                path = SIGNED / group / packet["source"]
                cases.append((path, name, prefix + name, row, values(packet, row, name)))
        with tempfile.TemporaryDirectory() as temp:
            lib = workers(Path(temp), source, {case[2] for case in cases})
            for path, name, native, row, (inputs, result, width) in cases:
                with self.subTest(case=row["id"]):
                    check_exports(self, lib, native, row["physical_inputs"], row["expected"]["physical_words"], width)
                    if row["id"] in ("mixed-input-bool-guard", "negative-only-record-input-refusal",
                                     "item-negative-one-outside-active-domain"):
                        with self.assertRaisesRegex(Diagnostic, "S_INPUT"):
                            request("run", path=path, entry=name, inputs=inputs)
                        continue
                    if row["id"] == "empty-nonzero-padding-refused":
                        result = 0  # The typed Empty has no padding.
                    actual = request("run", path=path, entry=name, inputs=inputs)["observation"]
                    expected = {"status": "trap"} if result is None else {"status": "ok", "result": result}
                    self.assertEqual(json.dumps(actual, sort_keys=True), json.dumps(expected, sort_keys=True))

    def test_scalar_histories(self):
        for group in ("", "bits", "counts", "divmod", "product", "shifts"):
            self.replay(SIGNED / group / "source.vive", {group: ""})

    def test_record_and_variant_histories(self):
        self.replay(SIGNED / "words.vive", {
            "records": "r_", "outcomes": "o_", "outcomes/inputs": "input_", "copyable-counts": "l_",
        })

    def test_record_payloads(self):
        for group, args, fields in (("outcomes", [-8, True], {"value": -8, "ready": True}),
                                    ("copyable-counts", [2, -3], {"value": -1, "raw": 5, "ready": True})):
            with self.subTest(group=group):
                row = request("run", path=SIGNED / group / "source.vive",
                              entry="record_boundary", inputs=args)["observation"]
                self.assertEqual(row["result"], {"tag": "Ok", "payload": [fields]})

    def test_equal_field_types_do_not_identify_distinct_aggregates(self):
        for form in ("variant {} = Good item:S", "record {} item:S"):
            declarations = ["pub " + form.format(name) + " derive copy forget" for name in ("A", "B")]
            source = "\n".join(["pub domain S = -9..=9", *declarations, "pub fn bad(val row:A):B => row"])
            with self.subTest(form=form), self.assertRaisesRegex(Diagnostic, "expected B, found A"):
                request("check", path="<source>", source=source)

    def test_invalid_wire_inputs(self):
        packet = json.loads((SIGNED / "NEGATIVES.json").read_text())
        for row in packet["cli_wire_refusals"]:
            with self.subTest(case=row["id"]), self.assertRaisesRegex(Diagnostic, "S_INPUT"):
                request("run", path=SIGNED / "source.vive", entry=row["entry"],
                        inputs=json.loads(row["input_json_text"]))

    def test_unsigned_maximum_is_not_a_signed_mask(self):
        for expression in ("x + word.max", "word.max * x", "x ^ word.max"):
            source = "pub domain I = i64\npub fn f(x:I):I => " + expression
            with self.subTest(expression=expression), self.assertRaisesRegex(Diagnostic, "expected (I, found word|word, found I)"):
                request("check", path="<source>", source=source)

    def test_constant_failures_keep_their_checks(self):
        for expression in ("1 / 0", "1 % 0", "0 >> I(-1)", "(1 << 63) >> 1", "(I.min * -1) * 0"):
            source = "pub domain I = i64\npub fn f():I => " + expression
            with self.subTest(expression=expression):
                row = request("run", path="<source>", source=source, entry="f", inputs=[])["observation"]
                self.assertEqual(row["status"], "err")
