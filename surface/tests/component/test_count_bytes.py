"""Compare typed byte windows and both record-filter loops with the frozen observations."""
import json
import os
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from surface.tests.native import Diagnostic, check, request


TESTS = Path(__file__).resolve().parents[1]
PACKET = json.loads((TESTS / "count-iteration/bytes/cases.json").read_text())
FILTER = TESTS.parent / "authoring/bytes/record-filter"


def observed(row, *, record=False):
    if row["fault"]:
        return {"status": "trap"}
    if not row["ok"]:
        return {"status": "err", "result": None}
    tag, *payload = row["words"]
    if tag == 0:
        payload = payload[:1] if record else []
    return {"status": "ok", "result": {"tag": ["Err", "Ok"][tag], "payload": payload}}


def counted(source):
    source = source.replace("  index := 0\n  while index < limit", "  for index in ..limit")
    return "".join(line for line in source.splitlines(True) if line.strip() != "index += 1")


class CountBytes(unittest.TestCase):
    def test_capture_shadow_break_and_reached_window(self):
        path = TESTS / "count-iteration/typed/bytes.vive"
        for program in PACKET["use_programs"]:
            mode = int(program["id"][1:])
            entry, extra = ("first", []) if mode == 4 else ("walk", [mode])
            for row in program["observations"]:
                with self.subTest(program=program["id"], case=row["id"]):
                    inputs = ["hex:" + row["hex"], *row["inputs"], *extra]
                    actual = request("run", path=str(path), entry=entry, inputs=inputs)
                    self.assertEqual(actual["observation"], observed(row))

    def test_count_and_while_preserve_filter_policy_and_provider_faults(self):
        packet = json.loads((FILTER / "cases.json").read_text())
        file = FILTER / "current.vive"
        while_loop = file.read_text()
        for_loop = counted(while_loop)
        self.assertIn("for index in ..limit", for_loop)
        original = TESTS / "libraries/borrowed-bytes/helpers/typed.vive"
        with TemporaryDirectory() as directory:
            for row in packet["cases"]:
                provider = original
                if row["provider"] != "values":
                    provider = Path(directory) / "provider.vive"
                    body = packet["providers"][row["provider"]]["source"]
                    provider.write_text(body.replace("proc read_", "pub proc read_"))
                for loop in (while_loop, for_loop):
                    with self.subTest(case=row["id"], counted=loop == for_loop):
                        source = loop.replace(os.path.relpath(original, FILTER), os.path.relpath(provider, FILTER))
                        inputs = ["hex:" + row["hex"], *row["inputs"]]
                        actual = request("run", path=str(file), source=source, entry=row["entry"], inputs=inputs)
                        self.assertEqual(actual["observation"], observed(row["expected"], record=True))

    def test_readonly_borrow_never_becomes_a_writable_place(self):
        for statement in ("input[0] = 1", "for i in ..input\n      continue"):
            source = f"pub fn run(input:bytes):word\n  for i in ..0\n    {statement}\n  return 0"
            with self.subTest(statement=statement), self.assertRaises(Diagnostic):
                check(source)
