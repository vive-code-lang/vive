"""Pure finite adapter tests; no Source, Core, Lean or native execution."""
import copy
from importlib import import_module
import json
from pathlib import Path
import unittest

ROOT = Path(__file__).resolve().parents[3]
PACKET = ROOT / "surface/tests/resources/count-iteration"
adapter = import_module("surface.tests.resources.count-iteration.reference")


def controls(**changes):
    result = dict(bytes=[11, 22, 33], open_refused=False, open_code=0,
                  read_error_at=0, read_code=0, close_refused=False, close_code=0)
    result.update(changes)
    return result


def tape_rows(script):
    return [(s.token_before, s.token_after, s.ok, s.data, s.reason)
            for s in adapter.read_tape(script)]


class AdapterTests(unittest.TestCase):
    def test_normal_reads_then_eof_attempts(self):
        self.assertEqual(tape_rows(controls()), [
            (0, 5, True, 11, "byte"), (5, 10, True, 22, "byte"),
            (10, 15, True, 33, "byte"), (15, 19, False, 0, "eof"),
            (19, 23, False, 0, "eof"), (23, 27, False, 0, "eof"),
        ])

    def test_refusal_does_not_consume_the_next_byte(self):
        self.assertEqual(tape_rows(controls(read_error_at=2, read_code=7)), [
            (0, 5, True, 11, "byte"), (5, 9, False, 7, "injected-refusal"),
            (9, 14, True, 22, "byte"), (14, 19, True, 33, "byte"),
            (19, 23, False, 0, "eof"), (23, 27, False, 0, "eof"),
        ])

    def test_refusal_at_first_attempt_and_error_zero(self):
        self.assertEqual(tape_rows(controls(bytes=[41], read_error_at=1))[:3], [
            (0, 4, False, 0, "injected-refusal"),
            (4, 9, True, 41, "byte"), (9, 13, False, 0, "eof"),
        ])

    def test_eof_and_refusal_have_distinct_reason_but_same_cursor(self):
        self.assertEqual(tape_rows(controls(bytes=[], read_error_at=2, read_code=64)), [
            (0, 4, False, 0, "eof"), (4, 8, False, 64, "injected-refusal"),
            (8, 12, False, 0, "eof"), (12, 16, False, 0, "eof"),
            (16, 20, False, 0, "eof"), (20, 24, False, 0, "eof"),
        ])

    def test_sixth_attempt_and_invalid_state_fail_closed(self):
        script = controls(bytes=[], read_error_at=6, read_code=7)
        self.assertEqual(tape_rows(script)[-1], (20, 24, False, 7, "injected-refusal"))
        source = (PACKET / "preserved/provider.vive").read_text()
        text = adapter.transform_provider(source, script, family="vloop")
        read = text.split("private proc raw_read ", 1)[1].split("\nend\n", 1)[0]
        self.assertEqual(read.count("eq handle "), 6)
        self.assertNotIn("eq handle 24 ", read)
        self.assertNotIn("eq handle 1 ", read)
        self.assertTrue(read.endswith("\n  fault"))
        close = text.split("private proc raw_close ", 1)[1].split("\nend\n", 1)[0]
        self.assertEqual(close.count("eq handle "), 7)
        self.assertIn("eq handle 24 -> adapter_close ", close)
        self.assertIn("\n  fault\n  adapter_close:\n  drop handle", close)

    def test_three_provider_families_keep_every_other_byte(self):
        paths = [
            ("preserved/provider.vive", "vloop"),
            ("representations/providers/reader-and-scalar.vive", "vloop"),
            ("migration/provider/exit-policy-foreign.vive", "vexit"),
        ]
        for path, family in paths:
            with self.subTest(path=path):
                source = (PACKET / path).read_text()
                result = adapter.transform_provider(source, controls(), family=family)
                restored = result
                for name, signature in adapter.SIGNATURES.items():
                    begin = f"private proc {name} {signature}\n"
                    start = restored.index(begin)
                    stop = restored.index("\nend\n", start) + len("\nend\n")
                    old = (f"private foreign trusted nounwind proc {name} c "
                           f"{family}_{name[4:]} {signature}\n")
                    restored = restored[:start] + old + restored[stop:]
                self.assertEqual(restored, source)
        # The importing wrapper is not a declaring leaf module, and is untouched.
        wrapper = (PACKET / "migration/provider/owned/library.vive").read_text()
        self.assertTrue(wrapper.startswith("import ../exit-policy-foreign.vive\n"))
        with self.assertRaises(ValueError):
            adapter.transform_provider(wrapper, controls(), family="vexit")

    def test_open_refusal_creates_no_usable_state(self):
        source = (PACKET / "preserved/provider.vive").read_text()
        script = controls(open_refused=True, open_code=0)
        self.assertEqual(adapter.read_tape(script), ())
        text = adapter.transform_provider(source, script, family="vloop")
        self.assertIn("data err data\n  set data 0\n  return err\nend", text)
        for name in ("raw_read", "raw_close"):
            body = text.split(f"private proc {name} ", 1)[1].split("\nend\n", 1)[0]
            self.assertEqual(body.split("\n", 1)[1], "  fault")

    def test_close_consumes_on_both_ordinary_exits(self):
        source = (PACKET / "preserved/provider.vive").read_text()
        for refused, code, tail in [(False, 64, "set data 0\n  return ok"),
                                    (True, 0, "set data 0\n  return err"),
                                    (True, 64, "set data 64\n  return err")]:
            with self.subTest(refused=refused, code=code):
                text = adapter.transform_provider(source, controls(close_refused=refused,
                                                   close_code=code), family="vloop")
                self.assertIn("adapter_close:\n  drop handle\n  " + tail, text)

    def test_strict_configuration_bounds_and_types(self):
        bad = [controls(bytes=[1, 2, 3, 4]), controls(bytes=[256]), controls(bytes=[True]),
               controls(bytes=(1,)), controls(open_refused=1), controls(close_refused="false"),
               controls(open_code=True), controls(read_code=-1), controls(close_code=2**64),
               controls(read_error_at=7), controls(read_error_at=False),
               {**controls(), "expected_client": 18}]
        del_key = controls(); del del_key["read_code"]; bad.append(del_key)
        for value in bad:
            with self.subTest(value=value), self.assertRaises(ValueError):
                adapter.validate_script(value)
        for a, c in [(7, 0), (0, 1), (2, 4), (True, 0), (1, False)]:
            with self.subTest(attempt=a, cursor=c), self.assertRaises(ValueError):
                adapter.encode(a, c)
        adapter.validate_script(controls(read_code=2**64-1))

    def test_declaration_ambiguity_and_wrong_symbol_refuse(self):
        source = (PACKET / "preserved/provider.vive").read_text()
        header = source.splitlines(keepends=True)[2]
        bad = [source + header, source.replace("vloop_read", "vexit_read"),
               source.replace("handle:word data?:word ok handle data err handle data",
                              "val handle:word data?:word ok handle data err handle data"),
               source + "private proc raw_read in handle:word ok handle err handle\n  return ok\nend\n",
               source.replace("\n", "\r\n")]
        for value in bad:
            with self.subTest(value=value[-100:]), self.assertRaises(ValueError):
                adapter.transform_provider(value, controls(), family="vloop")

    def test_fresh_deterministic_replacement_does_not_mutate_controls(self):
        script = controls(read_error_at=2, read_code=64)
        before = copy.deepcopy(script)
        source = (PACKET / "preserved/provider.vive").read_text()
        first = adapter.transform_provider(source, script, family="vloop")
        self.assertEqual(script, before)
        self.assertEqual(first, adapter.transform_provider(source, script, family="vloop"))
        self.assertNotIn("vloop_open", first)
        self.assertIn("set handle 9\n  set data 64\n  return err", first)

    def test_frozen_75_history_control_inventory_without_client_answers(self):
        inputs = ["legacy/observations.json", "bound/observations.json",
                  "additional/scalar-overflow/observations.json",
                  "additional/owning-zero-exit/observations.json",
                  "additional/nested/observations.json",
                  "additional/payload-boundary/observations.json",
                  "acquirers/observations.json"]
        rows = [row for path in inputs
                for row in json.loads((PACKET / path).read_text())["cases"]]
        self.assertEqual(len(rows), 70)
        self.assertEqual(len({row["id"] for row in rows}), 70)
        source = (PACKET / "preserved/provider.vive").read_text()
        max_bytes = max_error_at = 0
        for row in rows:
            with self.subTest(id=row["id"]):
                # Read only controls; never use expected_public/reference/native.
                script = row["provider"]
                max_bytes = max(max_bytes, len(script["bytes"]))
                max_error_at = max(max_error_at, script["read_error_at"])
                result = adapter.transform_provider(source, script, family="vloop")
                self.assertIn("\n  fault\nend\n", result)
        self.assertEqual((max_bytes, max_error_at), (3, 2))
        migration = json.loads((PACKET / "migration/contract.json").read_text())
        m1 = migration["intended_R1"]["cases"]
        self.assertEqual(len(m1), 5)
        self.assertTrue(all("provider" not in row for row in m1))
        # M1 has no operations; the future receiver must choose explicit controls.
        foreign = (PACKET / "migration/provider/exit-policy-foreign.vive").read_text()
        inert = controls(bytes=[])
        result = adapter.transform_provider(foreign, inert, family="vexit")
        self.assertNotIn("private foreign ", result)


if __name__ == "__main__":
    unittest.main()
