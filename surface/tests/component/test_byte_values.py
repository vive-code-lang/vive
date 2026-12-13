"""Typed byte reads, mutable snapshots and their original public domains."""
import json
from pathlib import Path
import subprocess
import unittest

from surface.tests.native import Diagnostic, check, request
from surface.tools.json_wire import encode

ROOT = Path(__file__).resolve().parents[3]
HERE = ROOT / "surface/tests/libraries/byte-values"
SOURCES = {"view": HERE / "typed.vive", "edit": HERE / "typed_mutable.vive"}


class ByteValues(unittest.TestCase):
    def test_public_access_and_numeric_domains(self):
        apis = json.loads((HERE / "APIS.json").read_text())["entries"]
        for mode, source in SOURCES.items():
            graph = json.loads(subprocess.check_output([ROOT / "core/.lake/build/bin/declarations", source]))
            entries = {p["name"]: p for p in graph["procedures"]}
            for key, api in apis.items():
                access, entry = key.split('/')
                if mode != access:
                    continue
                with self.subTest(entry=key):
                    spec = api["functions"][entry]
                    view, *args, out = entries[entry]["formals"]
                    self.assertEqual(view["ty"]["kind"], {"view": "bytes", "edit": "mutbytes"}[mode])
                    self.assertTrue(view["ok"] and view["err"])
                    for arg, (name, domain) in zip(args, spec["parameters"][1:], strict=True):
                        self.assertEqual(arg["name"], name)
                        self.assertEqual(arg["ty"]["bounds"], list(map(int, api["domains"][domain])))
                    result = spec["result"]
                    if result == "Change":
                        self.assertEqual(out["ty"]["name"], result)
                        change = next(v for v in graph["nominals"] if v["name"] == result)
                        for alt, (name, domains) in zip(change["alternatives"], api["sums"][result], strict=True):
                            self.assertEqual(alt["name"], name)
                            self.assertEqual([t["bounds"] for t in alt["payload"]], [api["domains"][d] for d in domains])
                    elif isinstance(result, dict):
                        self.assertEqual([t["bounds"] for t in out["ty"]["arguments"]],
                                         [api["domains"][d] for d in result["Result"]])
                    else:
                        self.assertEqual(out["ty"]["bounds"], list(map(int, api["domains"][result])))

    def test_original_values_and_mutated_bytes(self):
        for row in json.loads((HERE / "CASES.json").read_text())["normal"]:
            source = SOURCES["edit" if row["mutable"] else "view"]
            with self.subTest(case=row["id"]):
                inputs = ["hex:" + bytes(row["bytes"]).hex(), *encode(row["inputs"])]
                actual = request("run", path=str(source), entry=row["entry"], inputs=inputs)["observation"]
                expected = row["expected"]
                if not expected["ok"]:
                    value = None
                elif row["entry"] in {"change", "refusal", "zero_error"}:
                    tag, *payload = expected["words"]
                    value = {"tag": ["Refused", "Changed"][tag], "payload": payload}
                else:
                    value, = expected["words"]
                observation = {"status": "ok" if expected["ok"] else "err", "result": value}
                if row["mutable"]:
                    observation["mutableBytes"] = [row["final_bytes"]]
                self.assertEqual(actual, observation)

    def test_checked_reads_and_invalid_projections(self):
        cases = json.loads((HERE / "REFUSALS.json").read_text())
        for row in cases["normal"] + cases["additional"][:2]:
            name = row["id"][:3]
            view = "Bytes" if name == "F10" else "bytes"
            position = "bool" if name == "F09" else "word"
            expr = row["expression"].replace("[-1]", "[-word(1)]")
            expr = expr if expr.startswith("Byte(") else f"Byte({expr})"
            source = (f"domain Bytes = 0..=255\ndomain Byte = 0..=255\n"
                      f"pub fn run(input:{view}, index:{position}):Byte => {expr}?\n")
            with self.subTest(case=row["id"]):
                if name in {"F03", "F04", "F06", "F08", "F10"}:
                    with self.assertRaises(Diagnostic):
                        check(source)
                    continue
                expected = {"F01": 4, "F02": 2, "F05": 4, "F07": None, "F09": 4}[name]
                inputs = ["hex:0304", True if position == "bool" else 1]
                actual = request("run", path="<source>", source=source, entry="run", inputs=inputs)["observation"]
                self.assertEqual(actual, {"status": "err" if expected is None else "ok", "result": expected})

    def test_readonly_view_cannot_acquire_mutable_access(self):
        for body in ("return input", "return input[..]"):
            with self.subTest(body=body), self.assertRaises(Diagnostic):
                check(f"pub fn run(input:bytes):mutbytes\n  {body}\n")
        with self.assertRaises(Diagnostic):
            check("fn mutate(edit input:mutbytes)\n  input[0] = 7\n"
                  "pub fn run(input:bytes)\n  mutate(edit input)?\n")

    def test_record_len_is_an_ordinary_field(self):
        source = """domain Bytes = 0..=255
record Pair len:Bytes derive copy forget
pub fn run(index:Bytes):Bytes
  pair := Pair(index)
  return pair.len
"""
        result = request("run", path="<source>", source=source, entry="run", inputs=[9])
        self.assertEqual(result["observation"], {"status": "ok", "result": 9})


if __name__ == "__main__":
    unittest.main()
