"""Replay the independently authored loop observations on typed sources."""
import json
import os
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from surface.tests.native import Diagnostic, check, request
from surface.tools.json_wire import encode


ROOT = Path(__file__).resolve().parents[3]
PACKET = ROOT / "surface/tests/count-iteration"
TYPED = PACKET / "typed"
CASES = json.loads((PACKET / "cases.json").read_text())
CORRECTION = json.loads((PACKET / "corrections.json").read_text())


class CountIteration(unittest.TestCase):
    def replay(self, file, case, entry, inputs, **fields):
        expected = case["expected"]
        if case["id"].startswith(("bad-", "full-word-bad-", "high-overflow", "high-full-word")):
            with self.assertRaises(Diagnostic) as caught:
                request("run", path=str(file), entry=entry, inputs=encode(inputs), **fields)
            self.assertEqual(caught.exception.code, "S_INPUT")
            self.assertFalse(expected["ok"])
            return
        result = request("run", path=str(file), entry=entry, inputs=encode(inputs), **fields)["observation"]
        value = None
        if expected["ok"]:
            if "order" in case:
                tag, code = expected["words"]
                value = {"tag": ["Err", "Ok"][tag], "payload": [code]}
            else:
                value, = expected["words"]
        self.assertEqual(result, {"status": "ok" if expected["ok"] else "err", "result": value})

    def test_captured_bounds_and_control_flow(self):
        for case in CASES["cases"]:
            with self.subTest(case=case["id"]):
                inputs = case["inputs"].copy()
                if case["entry"] == "run" and inputs[3] in (0, 1):
                    inputs[3] = bool(inputs[3])
                self.replay(TYPED / "main.vive", case, case["entry"], inputs)

    def test_nominal_and_checked_bounds(self):
        entries = {
            "body-derived-domain": "body", "caller-derived-domain": "caller",
            "singleton-zero-domain": "singleton", "imported-domain-identity": "imported",
            "nominal-Bytes-Words": "nominal", "endpoint-guards-before-first-return": "guards",
        }
        file = TYPED / "bounds.vive"
        for group in CASES["additional_programs"]:
            entry = entries[group["id"]]
            cases = group["observations"]
            if group["id"] == CORRECTION["replace_program_id"]:
                source = file.read_text().replace("n - z", "n / z")
                for case in cases:
                    if case["id"].startswith("divide-"):
                        self.replay(file, case, entry, case["inputs"], source=source)
                cases = CORRECTION["observations"]
            for case in cases:
                with self.subTest(entry=entry, case=case["id"]):
                    self.replay(file, case, entry, case["inputs"])

    def test_a_provider_count_cannot_authorize_a_missing_element(self):
        packet = CASES["host_diagnostic"]
        client = TYPED / "host.vive"
        original = ROOT / packet["provider"]["path"]
        hosts = ROOT / packet["provider"]["host_path"]
        with TemporaryDirectory() as directory:
            changed = Path(directory) / "provider.vive"
            body = original.read_text()
            start = body.index("\n", body.index("pub proc host_order_count")) + 1
            stop = body.index("end\n", start)
            body = body[:start] + packet["mutation"]["replacement_body"] + body[stop:]
            changed.write_text(body.replace(os.path.relpath(hosts, original.parent), os.path.relpath(hosts, directory)))
            altered = client.read_text().replace(os.path.relpath(original, TYPED), os.path.relpath(changed, TYPED))
            for case in packet["observations"]:
                with self.subTest(case=case["id"]):
                    source = client.read_text() if case["provider"] == "original" else altered
                    self.replay(client, case, "run", [case["order"]], source=source)

    def test_writing_the_index_leaves_the_captured_sequence_intact(self):
        source = """pub fn run():word
  total := 0
  for i in 2..=4
    total += i
    i = 0
  return total
"""
        self.assertEqual(request("run", path="<source>", source=source, entry="run", inputs=[])["observation"],
                         {"status": "ok", "result": 9})

    def test_index_scope_and_zero_trip_checks(self):
        cases = [
            ("for i in ..i\n    continue\n  return 0", "unknown"),
            ("for i in ..2\n    continue\n  return i", "unknown"),
            ("for i in ..0\n    x := missing()?\n  return 0", "missing"),
            ("for i in ..n\n    return i\n  return 0", "word"),
            ("for i in ..2\n    return i", "live"),
        ]
        for body, message in cases:
            with self.subTest(body=body), self.assertRaisesRegex(Diagnostic, message):
                check("domain N = 0..=4\npub fn run(n:N):word\n  " + body)
