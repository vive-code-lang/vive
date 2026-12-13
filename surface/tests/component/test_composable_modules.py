"""Replay nested calls, cleanup and loans through checked imports."""
import ctypes as ct
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[3]
CORE = ROOT / "core"
BIN = CORE / ".lake/build/bin"
HERE = ROOT / "surface/tests/modules/composition"
ENTRY = HERE / "entry.vive"
WORD, SIGNED = ct.c_uint64, ct.c_int64


def reference(source, name, *inputs):
    return json.loads(subprocess.check_output([BIN / "vive", "run", source, name, *map(str, inputs)]))


def sites(source, line):
    number = source.read_text().splitlines().index(line) + 1
    command = [BIN / "vive", "inspect", source, "run", f"line:{number}"]
    return json.loads(subprocess.check_output(command))["sites"]


class ComposableModules(unittest.TestCase):
    def setUp(self):
        self.work = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.released = []
        self.observe = ct.CFUNCTYPE(None, SIGNED)(self.released.append)

    def native(self, source, entry, args):
        command = [BIN / "nativeC", "export", source, entry, "vive_probe"]
        shim = b""
        if source == ENTRY:
            command += ["--trust-foreign-module", HERE / "provider.vive"]
            shim = b"""
void (*observer)(uint64_t);
void release_value(uint64_t value) { observer(value); }
"""
        library = self.work / (entry + ".so")
        code = subprocess.check_output(command)
        subprocess.run([os.environ.get("CC", "clang"), "-x", "c", "-O2", "-shared", "-fPIC",
                        "-I", CORE / "runtime", "-o", library, "-"], input=code + shim, check=True)
        native = ct.CDLL(str(library))
        if shim:
            ct.c_void_p.in_dll(native, "observer").value = ct.cast(self.observe, ct.c_void_p).value
        probe = native.vive_probe
        probe.argtypes, probe.restype = args, ct.c_bool
        return probe

    def test_imported_owner_transfers_and_branch_cleanup(self):
        for entry in ("consume", "throughPair", "throughBatch"):
            probe = self.native(ENTRY, entry, [SIGNED, ct.POINTER(SIGNED)])
            for n, expected in [(0, 0), (12, 12), (127, None)]:
                with self.subTest(entry=entry, n=n):
                    self.assertEqual(reference(ENTRY, entry, n),
                                     {"status": "err" if expected is None else "ok", "result": expected})
                    self.released.clear()
                    result = SIGNED(88)
                    ok = probe(n, ct.byref(result))
                    self.assertEqual((ok, result.value), (False, 88) if expected is None else (True, expected))
                    # A refusal in the last argument must dispose both owners in the first.
                    self.assertEqual(self.released, [-2, -1])

    def reject(self, source, file, text, reason):
        file.write_text(text)
        result = subprocess.run([BIN / "vive", "check", source], capture_output=True, text=True)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn(str(file), result.stderr)
        self.assertIn(reason, result.stderr)

    def test_alias_and_access_errors_stay_local(self):
        for name in ("entry", "boxes", "provider"):
            shutil.copy(HERE / (name + ".vive"), self.work)
        for name, original, replacement, reason in [
            ("entry", "finish(move first, move second", "finish(move first, move first", "duplicate slot"),
            ("boxes", "load_box(cell, left, right", "load_box(cell, right, left", "expected Box, found ref<Box>"),
            ("boxes", "on fail fail\n    invoke close temp either", "on fail fail", "different ownership states"),
        ]:
            file = self.work / (name + ".vive")
            before = file.read_text()
            self.reject(self.work / ENTRY.name, file, before.replace(original, replacement), reason)
            file.write_text(before)

    def test_windows_and_mixed_owners_on_success_and_refusal(self):
        # A bad window precedes add. A bad signed payload refuses while the temporary is live.
        cases = [(b'\x01\x09', 2, [0, 4], 2), (b'\x00\xc8', 2, None, 2),
                 (b'\x07', 3, None, 0), (b'', 0, [0, 0], 0),
                 (b'\xfe', 1, None, 1), (b'\xff', 1, [1, 0], 1)]
        probe = self.native(ENTRY, "observe",
                            [ct.c_void_p, ct.c_size_t, WORD, ct.POINTER(WORD), ct.POINTER(SIGNED)])
        for data, count, expected, opened in cases:
            self.assertEqual(reference(ENTRY, "observe", "hex:" + data.hex(), count),
                             {"status": "err" if expected is None else "ok", "result": expected})
            self.released.clear()
            tag, value = WORD(77), SIGNED(88)
            ok = probe(data, len(data), count, ct.byref(tag), ct.byref(value))
            self.assertEqual((ok, tag.value, value.value),
                             (False, 77, 88) if expected is None else (True, *expected))
            self.assertEqual(self.released, [-1] * opened + [2, 1, 0, -2, -1])

    def assert_nested_map(self, source, cases):
        probe = self.native(source, "observe", [WORD] * 3 + [ct.POINTER(WORD)] * 4)
        for inputs, scalar, payload in cases:
            self.assertEqual(reference(source, "get", *inputs), {"status": "ok", "result": scalar})
            self.assertEqual(reference(source, "observe", *inputs), {"status": "ok", "result": payload})
            result = [WORD(77) for _ in payload]
            self.assertTrue(probe(*inputs, *map(ct.byref, result)))
            self.assertEqual([w.value for w in result], payload)

    def test_nested_result_after_map_removal(self):
        key = 2**64 - 1
        self.assert_nested_map(HERE / "removal.vive", [
            ((key, 217, key), 217, [0, 0, key, 217]),
            ((key, 217, 0), 1, [0, 1, 0, 0]),
        ])

    def resident(self):
        for name in ("resident.vive", "resident-provider.vive"):
            shutil.copy(HERE / name, self.work)
        return self.work / "resident.vive"

    def test_nested_loans_close_at_their_owning_loop_or_function_exit(self):
        path = self.resident()
        self.assert_nested_map(path, [
            ((11, 217, 11), 222, [0, 0, 5, 217]),
            ((11, 7, 11), 0, [1, 0, 0, 0]),
            ((11, 217, 0), 1, [0, 1, 0, 0]),
            ((11, 217, 19), 1, [0, 1, 0, 0]),
        ])
        changed = path.read_text().replace("ref.word right second",
                                            "h.put(edit other, 11, 0)?\n            ref.word right second")
        self.reject(path, path, changed, "'other' has a live read span or reference")

    def test_named_owner_survives_payload_wildcards(self):
        path = self.resident()
        path.write_text(path.read_text().replace("other", "_owner"))
        row = sites(path, "  h.put(edit _owner, move second_key, move value)?")[0]
        self.assertIn("_owner", [s["sourceName"] for s in row["slots"] if s["state"] == "live"])
        for value, expected in [(217, 222), (7, 0)]:
            self.assertEqual(reference(path, "get", 11, value, 11), {"status": "ok", "result": expected})
        path.write_text(path.read_text().replace("_owner", "_"))
        refused = subprocess.run([BIN / "vive", "check", path], capture_output=True, text=True)
        self.assertEqual(refused.returncode, 1)
        self.assertIn("unknown place '_'", refused.stderr)

    def test_loop_index_shadows_a_consumed_owner(self):
        path = self.resident()
        arm = "    if other == 1 return Outcome.Ok(Found.Absent())"
        path.write_text(path.read_text().replace("  drop other, map", "  drop other, map\n  for other in ..2\n" + arm))
        self.assertEqual(reference(path, "get", 11, 217, 11), {"status": "ok", "result": 1})
        row = next(r for r in sites(path, arm) if r["instruction"] == ["return", "ok"])
        self.assertIn("other", [s["sourceName"] for s in row["slots"] if s["state"] == "vacant"])

    def test_host_index_call_can_transfer_an_owner_before_get(self):
        def record(name, *fields):
            return dict(kind="record", name=name, fields=fields)

        def rows(*values):
            return dict(kind="slice", items=values)

        def word(n):
            return dict(kind="word", value=n)

        group = record("Group", rows(record("Row", word(8)), record("Row", word(21))))
        tree = record("Tree", rows(group))
        # The empty tree refuses before transfer. The next two failures follow transfer.
        cases = [(record("Tree", rows()), 0, []), (tree, 2**64-1, []), (tree, 1, []), (tree, 0, [21])]
        tape = self.work / "input.json"
        tape.write_text(json.dumps([dict(id=str(i), procedure="run", inputs=[root, word(index)])
                                    for i, (root, index, _) in enumerate(cases)]))
        observer = ROOT / "surface/tests/host-ordering/HostReference.lean"
        actual = json.loads(subprocess.check_output(
            ["lake", "env", "lean", "--run", observer, HERE / "capture.vive", tape], cwd=CORE,
            env=dict(os.environ, VIVE_LIBRARY_ROOT=str(ROOT))))
        self.assertEqual([(r["ok"], r["words"], r["fault"]) for r in actual],
                         [(bool(words), words, None) for _, _, words in cases])
