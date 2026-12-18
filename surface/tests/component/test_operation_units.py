"""An imported terminal consumes an anchored duty on either ordinary exit."""
import ctypes as ct
import json
import os
from pathlib import Path
import shlex
import subprocess
import tempfile
import unittest

from core.tests.integration.native_workers import load_workers
from surface.tests.operations.read_receiver import edit_procedure, replace_once
from core.tests.integration.reference_cases import Call, check_calls

ROOT = Path(__file__).resolve().parents[3]
CORE = ROOT / "core"
BIN = CORE / ".lake/build/bin"
PROTOCOL = CORE / "bench/resource/owned-read"
CASES = ROOT / "surface/tests/operations/retire/cases.json"
SOURCE = (PROTOCOL / "retire.vive").read_text()
PROVIDER = (PROTOCOL / "protocol.vive").read_text()

# Only the provider can invoke its private issuer.
DRIVER = """
import retire (report)

pub fn fixture_observe(generation increment:word) -> tag value:word
  using home:buffer<word> := ..0
  slot := home[..]
  ready := fixture_ready(edit slot, generation)
  invoke report(slot, ready, increment, tag, value)?
"""


def refusing_provider():
    return edit_procedure(PROVIDER, "close_ready", lambda text: replace_once(text, "return ok", "return err"))


def body(text):
    head, rest = SOURCE.split("  if try invoke close_ready", 1)
    return head + text + "\n\npub fn report" + rest.split("pub fn report", 1)[1]


class OperationUnits(unittest.TestCase):
    def setUp(self):
        self.work = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.provider = self.work / "protocol.vive"
        self.client = self.work / "retire.vive"
        self.client.write_text(SOURCE)
        self.provider.write_text(PROVIDER + DRIVER)

    def test_terminal_exit_and_later_refusal(self):
        cases = json.loads(CASES.read_text())
        word = ct.c_uint64
        for profile, provider in [("actual", PROVIDER), ("refusal-control", refusing_provider())]:
            self.provider.write_text(provider + DRIVER)
            image = load_workers(CORE, os.getenv("CC", "clang"), self.work, self.provider, names=["fixture_observe"])
            probe = image.vive_fixture_observe
            probe.argtypes, probe.restype = [word, word, ct.POINTER(word), ct.POINTER(word)], ct.c_bool
            calls = []
            for increment, exit_ in enumerate(("returned", "trapped")):
                expected = cases["expected"][profile][exit_]
                for generation in cases["generations"]:
                    tag, value = word(777), word(888)
                    ok = probe(generation, increment, ct.byref(tag), ct.byref(value))
                    self.assertEqual({"ok": ok, "words": [tag.value, value.value]}, expected)
                    calls.append(Call("fixture_observe", (generation, increment),
                                      expected["words"] if expected["ok"] else None))
            check_calls(self.provider, calls, CORE)

    def test_independent_caller_observes_allocation_denial_before_minting(self):
        peer = CASES.parent / "peer"
        driver = (peer / "provider-driver.vive.inc").read_text()
        units = []
        for policy, provider in [("stock", PROVIDER), ("refusal", refusing_provider())]:
            self.provider.write_text(provider + driver)
            calls = [Call("scripted_run", (n,), 73 if policy == "stock" and deny == -1 else None,
                          deny=deny, attempts=1)
                     for deny in (-1, 0) for n in (0, 7, 2**64 - 1)]
            check_calls(self.provider, calls, CORE)
            unit = self.work / (policy + ".c")
            with unit.open("w") as f:
                subprocess.run([BIN / "nativeC", "export", self.provider, "scripted_run",
                                "vive_scripted_" + policy], stdout=f, check=True)
            units.append(unit)
        host = self.work / "host"
        subprocess.run([os.getenv("CC", "cc"), "-std=c11", *shlex.split(os.getenv("CFLAGS", "-O2")),
                        "-I", CORE / "runtime", "-include", peer / "hooks.h",
                        *units, peer / "host.c", "-o", host], check=True)
        subprocess.run([host], check=True)
        raw = subprocess.run([BIN / "nativeC", "export", self.client, "report", "vive_external_sink"],
                             capture_output=True, text=True)
        self.assertNotEqual(raw.returncode, 0)
        self.assertIn("Ready", raw.stderr)
        self.assertFalse(raw.stdout)
        self.provider.write_text(PROVIDER + driver.replace("import retire (report)", "import retire (report, retire)"))
        private = subprocess.run([BIN / "vive", "check", self.provider], capture_output=True, text=True)
        self.assertNotEqual(private.returncode, 0)
        self.assertIn("does not export 'retire'", private.stderr)

    def test_anchor_and_custody_survive_permutation(self):
        text = SOURCE.replace("retire(slot:word[], take ready:Ready@slot)", "retire(take task:Ready@home, home:word[])")
        text = text.replace("close_ready(slot, ready)", "close_ready(home, task)")
        self.client.write_text(text.replace("retire(slot, move ready)", "retire(move ready, slot)"))
        within = json.loads(subprocess.check_output([BIN / "declarations", "--within", self.client]))
        retire = next(p for p in within["procedures"] if p["name"] == "retire")
        duty, view = retire["formals"][:2]
        self.assertEqual((duty["loanFrom"], duty["ok"], duty["err"]), ("home", False, False))
        self.assertEqual((view["ok"], view["err"]), (True, True))
        ready = next(t for t in within["nominals"] if t["name"] == "Ready")
        self.assertEqual((ready["constructible"], ready["anchor"]), (False, view["ty"]))
        public = json.loads(subprocess.check_output([BIN / "declarations", self.client]))
        self.assertNotIn("retire", [p["name"] for p in public["procedures"]])
        check_calls(self.provider, [Call("fixture_observe", (3, 0), [0, 0])], CORE)

    def test_refusal_must_settle_the_duty(self):
        self.client.write_text(body("""  n:Done := 0
  return Reply.Ok(n + finish(slot, move ready))

fn finish(slot:word[], take ready:Ready@slot):Done
  invoke close_ready(slot, ready)?
  return 0"""))
        check_calls(self.provider, [Call("fixture_observe", (1, 0), [0, 0])], CORE)
        guarded = """  on fail
    invoke close_ready(slot, ready) either
    fail
  guard slot.len != 0
  on fail fail
"""
        self.client.write_text(SOURCE.replace("  if try invoke", guarded + "  if try invoke"))
        check_calls(self.provider, [Call("fixture_observe", (1, 0), None)], CORE)

    def test_reject_missing_duplicate_and_misdirected_consumption(self):
        cases = [
            (body("  drop ready\n  return Reply.Ok(0)"), "has no implicit disposer"),
            (SOURCE + "\nfn wrong(slot other:word[], take ready:Ready@slot)\n  invoke close_ready(other, ready)?\n",
             "belongs to a different view"),
            (SOURCE.replace("Ready, close_ready", "Ready, close_ready, fixture_ready"), "does not export 'fixture_ready'"),
        ]
        for statement, reason in [
            ("if slot.len == 0 return Reply.Ok(0)", "'ready' must be vacant"),
            ("n := 1 / slot.len", "'ready' must be vacant"),
            ("invoke close_ready(slot, ready)?", "'ready' is not definitely live"),
            ("invoke close_ready(ready, slot)?", "expected slice<word>"),
            ("duplicate := ready", "does not permit copying"),
            ("unpack ready _", "private to its module"),
            ("n:Done := 1", "outside range"),
        ]:
            cases.append((SOURCE.replace("  if try invoke", f"  {statement}\n  if try invoke"), reason))
        for text, reason in cases:
            with self.subTest(reason=reason):
                self.client.write_text(text)
                failed = subprocess.run([BIN / "vive", "check", self.provider], capture_output=True, text=True)
                self.assertNotEqual(failed.returncode, 0)
                self.assertIn(str(self.client), failed.stderr)
                self.assertIn(reason, failed.stderr)
