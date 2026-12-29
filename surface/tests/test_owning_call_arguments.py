# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Nested writer calls: checked frames, custody, publication and argument order."""
from collections import defaultdict
from itertools import product
import json
import os
from pathlib import Path
import shutil
import tempfile
import unittest

from surface.tests.envelope_cases import CORE, PUBLIC, TESTS, WRITER, rows, run, writer
from surface.tests.fixtures.core import collection_rows
from surface.tools.native_frontend import Diagnostic, request

PACKET = TESTS / "modules/owning-call-arguments"
TRACE = PACKET / "trace"
SUPPORT = TESTS.parent / "spec/examples/support"
CASES = rows(PACKET / "CASES.json")
ORDER = json.loads((TRACE / "CASES.json").read_text())
EFFECTS = {row["id"]: row for row in rows(writer.OWNERS)}
APIS = json.loads((PUBLIC / "CASES.json").read_text())["client_api"]


def replace(source, before, after):
    if source.count(before) != 1:
        raise ValueError(f"expected one source anchor: {before}")
    return source.replace(before, after)


def client_source(client, nested, chain):
    source = (PACKET / "client.vive").read_text()
    if client == "b":
        source = replace(source, "Score = 0..=63", "Score = 0..=1")
        source = replace(source, "return Score(code)", "if code == 0 return 1\n  return 0")
    call = "p.relay(move report, stage)"
    if nested:
        return replace(source, call, f"p.relay({call}, 0)") if chain else source
    body = f"first := {call}\n  "
    if chain:
        body += "second := p.relay(move first, 0)\n  "
    owner = "second" if chain else "first"
    return replace(source, f"return guarded({call}, gate)", body + f"return guarded(move {owner}, gate)")


def trace_source(nested):
    source = (PACKET / "trace_client.vive").read_text()
    if nested:
        return source
    return replace(source, "return prepare(first, traced_relay(move report, inner), right)",
                   """returned := traced_relay(move report, inner)
  on fail
    invoke p.discard(returned) either
    fail
  last := step(30, right)
  on fail fail
  return ordered(first, move returned, last)""")


class OwningCallArguments(unittest.TestCase):
    def setUp(self):
        self.work = Path(self.enterContext(tempfile.TemporaryDirectory()))

        def copy(path):
            target = self.work / path.relative_to(TESTS.parent)
            target.parent.mkdir(parents=True, exist_ok=True)
            return shutil.copy(path, target)

        self.provider = copy(WRITER / "writer.vive")
        copy(WRITER / "owning-candidate.vive")
        copy(PUBLIC / "policy.vive")
        self.root = self.work / PACKET.relative_to(TESTS.parent)
        self.root.mkdir()

    def admit(self, path, entry):
        # Current exports use checked frames, not selectable inline/shared lowering.
        api = request("api", path=path, entry=entry)
        self.assertEqual((api["profile"], api["module"]), ("frame", path.stem))
        selected, = api["functions"]
        self.assertEqual(selected["name"], entry)
        self.assertNotIn("nominals", api)
        report = request("emit-core-export", path=path, entry=entry, outputDir=self.work)
        self.assertTrue(report["mappings"])
        emitted = self.work / "export.vive"
        emitted.write_text(report["core"])
        run(CORE / ".lake/build/bin/vive", "check", emitted)
        return api

    def test_explicit_binding_and_nested_actuals_keep_both_scalar_client_apis(self):
        for client in ("a", "b"):
            expected = APIS[client]
            path = self.root / (expected["module"] + ".vive")
            control = None
            for chain, nested in product((False, True), repeat=2):
                with self.subTest(client=client, chain=chain, nested=nested):
                    path.write_text(client_source(client, nested, chain))
                    api = self.admit(path, "run")
                    if control is None:
                        control = api
                    else:
                        self.assertEqual(api, control)
                    # Client domains are local; the frame spelling of Bool is bool.
                    self.assertEqual(api["domains"], {
                        name.split(".")[-1]: {"bounds": bounds}
                        for name, bounds in expected["domains"].items()})
                    sig, = request("signature", path=path, entry="run")["signatures"]
                    self.assertEqual([[p["name"], p["type"]] for p in sig["parameters"]],
                                     [["a", "Byte"], ["b", "Byte"], ["post", "bool"], ["gate", "Guard"]])
                    self.assertEqual([s["type"] for s in sig["success"]], ["Score"])

    def test_two_nested_stages_use_the_same_ordinary_call_contract(self):
        path = self.root / "client_a.vive"
        path.write_text(client_source("a", True, True))
        relay, = request("signature", path=path, entry="p.relay")["signatures"]
        self.assertEqual(relay["parameters"][0]["mode"], "take")
        meta = json.loads(run(CORE / ".lake/build/bin/declarations", "--within", path))
        frames = {p["name"]: p["formals"] for p in meta["procedures"]}
        owner, _, result = frames["p.relay"]
        for slot in (owner, result, frames["p.finish"][0], frames["guarded"][0]):
            self.assertEqual(slot["ty"], frames["w.flush_outcome"][1]["ty"])
        self.assertEqual([(s["entry"], s["ok"], s["err"]) for s in (owner, result)],
                         [(True, False, False), (False, True, False)])

    def test_frozen_old_use_duplicate_nominal_and_mode_neighbors_refuse(self):
        path = PACKET / "client.vive"
        source = path.read_text()
        # Two distinct takes are legal now. Reusing one duty for both is not.
        pair = """
fn pair(take first:WriteState, take second:WriteState)
  invoke p.discard(first) either
  invoke p.discard(second) either
"""
        request("check", path=path, source=source + pair)
        cases = {
            "old-use-after-transfer": ("""fn bad(take report:WriteState):Code
  invoke p.discard(report) either
  return guarded(p.relay(move report, 0), 0)""", "not definitely live"),
            "old-use-in-later-actual": ("""fn bad(take report:WriteState)
  pair(p.relay(move report, 0), move report)""", "not definitely live"),
            "duplicate-take-signature": ("""fn bad(take report:WriteState)
  pair(move report, move report)""", "duplicate slot"),
            "same-layout-nonexact": ("""sealed variant Other = Cleaned clean:w.Clean | DirtyLeft dirty:w.Dirty code:Code | NoReceipt uncertain:w.Uncertain code:Code
fn bad(take held:Other):Code => guarded(p.relay(move held, 0), 0)""", "expected WriteState, found Other"),
            "missing-take": ("fn bad(report:WriteState):WriteState => p.relay(move report, 0)",
                             "read-only.*take report"),
            "edit-mode-return": ("fn bad(edit report:WriteState):WriteState => move report",
                                 "not definitely live"),
            "unsupported-split-result": ("""fn split(take report:WriteState) -> held:WriteState, flag:word
  return move report, 0
fn bad(take report:WriteState):Code => guarded(split(move report), 0)""", "bind the result places together"),
        }
        self.assertEqual(set(cases), {r["id"] for r in rows(PACKET / "NEGATIVES.json")})
        for name, (body, reason) in cases.items():
            with self.subTest(case=name), self.assertRaisesRegex(Diagnostic, reason):
                request("check", path=path, source=source + pair + "\n" + body + "\n")

    def test_an_unnamed_writer_cannot_unwind_a_later_refusal(self):
        path = PACKET / "client.vive"
        bad = """
fn bad(take report:WriteState, gate:Guard):Code
  return p.finish(p.relay(move report, 0), p.Guard(Tiny(gate)), false)
"""
        with self.assertRaisesRegex(Diagnostic, "no implicit disposer"):
            request("check", path=path, source=path.read_text() + bad)

    def reference(self, path, effect, batch):
        script = writer.scripted_writer(effect["actions"], **effect["model_flags"])
        self.provider.write_text("\n".join(script) + "\n")
        observations = collection_rows(path, [row for row, _ in batch])
        for (row, reply), actual in zip(batch, observations, strict=True):
            with self.subTest(reference=row["id"]):
                expected = dict(status="returned" if reply["ok"] else "trap", words=reply["words"],
                                elements_held=reply["elements_held"], fault=None)
                self.assertEqual({key: actual[key] for key in expected}, expected)

    def native(self, path, stamp=None):
        trust = ["--trust-foreign-module", self.provider]
        extra = []
        symbol = "vive_writer_run"
        host = PUBLIC / "host.c"
        if stamp:
            trust.extend(["--trust-foreign-module", stamp])
            extra = ["-I", TRACE, "-include", TRACE / "trace.h", TRACE / "trace.c"]
            symbol = "vive_trace_run"
            host = TRACE / "host.c"
        worker = self.work / "worker.c"
        worker.write_text(run(CORE / ".lake/build/bin/nativeC", "export", path, "surface_export", symbol, *trust))
        binary = self.work / "observe"
        actor = writer.ACTOR
        run(os.environ.get("CC", "cc"), "-std=c11", "-O2", "-D_POSIX_C_SOURCE=200809L",
            "-I", CORE / "runtime", "-I", actor, "-include", actor / "writer_actor.h",
            *extra, worker, actor / "writer_actor.c", host, "-o", binary)
        return binary

    def test_writer_publication_and_selected_terminal_on_both_exits(self):
        # The current provider checks Code64 at flush, not at a later payload match.
        # The frozen publication, file effects and single terminal still apply.
        for client in ("a", "b"):
            path = self.root / f"client_{client}.vive"
            batches = defaultdict(list)
            for row in CASES:
                batches[row["effects_id"]].append((row, row["clients"][client]))
            for chain, nested in product((False, True), repeat=2):
                with self.subTest(chain=chain, client=client, nested=nested):
                    path.write_text(client_source(client, nested, chain))
                    shutil.copy(WRITER / "writer.vive", self.provider)
                    binary = self.native(path)
                    for key, batch in batches.items():
                        effect = EFFECTS[key]
                        self.reference(path, effect, batch)
                        for row, reply in batch:
                            with self.subTest(native=row["id"]):
                                self.assertEqual(row["actor_scenario"], effect["actor_scenario"])
                                actual = json.loads(run(binary, row["actor_scenario"], *row["inputs"]))
                                self.assertEqual(actual, dict(ok=reply["ok"], words=reply["words"],
                                                              raw_words=reply["raw_words"],
                                                              actor=effect["expected_native"]["actor"]))

    def test_ordering_trace_and_refusal_prefixes(self):
        path = self.root / "trace_client.vive"
        support = self.work / SUPPORT.relative_to(TESTS.parent)
        support.mkdir(parents=True)
        shutil.copy(SUPPORT / "fields.vive", support)
        stamp = support / "stamp.vive"
        effect = EFFECTS[ORDER["effects_id"]]
        self.assertEqual(ORDER["actor_scenario"], effect["actor_scenario"])
        control = None
        for nested in (False, True):
            with self.subTest(nested=nested):
                path.write_text(trace_source(nested))
                shutil.copy(WRITER / "writer.vive", self.provider)
                shutil.copy(SUPPORT / stamp.name, stamp)
                api = self.admit(path, ORDER["entry"])
                if nested:
                    self.assertEqual(api, control)
                else:
                    control = api
                sig, = request("signature", path=path, entry=ORDER["entry"])["signatures"]
                self.assertEqual([p["name"] for p in sig["parameters"]], ORDER["inputs"])
                ordered, = request("signature", path=path, entry="ordered")["signatures"]
                self.assertEqual(ordered["parameters"][1]["mode"], "take")
                relay, = request("signature", path=path, entry="traced_relay")["signatures"]
                self.assertEqual(relay["success"][0]["type"], ordered["parameters"][1]["type"])
                binary = self.native(path, stamp)
                batch = [(row, row["publication"]) for row in ORDER["rows"]]
                for row, reply in batch:
                    with self.subTest(native=row["id"]):
                        actual = json.loads(run(binary, *row["inputs"]))
                        self.assertEqual(actual, dict(ok=reply["ok"], words=reply["words"],
                                                      raw_words=reply["raw_words"],
                                                      actor=effect["expected_native"]["actor"],
                                                      trace=dict(tags=row["trace"], overflow=False)))
                # Only the native host observes order. Reference checks publication and custody.
                stamp.write_text("pub fn stamp(tag:word) -> data:word ! data\n  return 0\n")
                self.reference(path, effect, batch)


if __name__ == "__main__":
    unittest.main()
