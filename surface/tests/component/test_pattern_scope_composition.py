"""Compare reader custody and selected payloads across lexical helper calls."""
from importlib import import_module
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from surface.tools.json_wire import encode
from surface.tools.native_frontend import Diagnostic, request

reader = import_module("surface.tests.pattern-in-scope.check")
HERE = reader.HERE.parent / "pattern-scope-composition"
SOURCE = HERE / "scopes.vive"
FACTS = json.loads((HERE / "cases.json").read_text())


def histories():
    for case in FACTS["cases"]:
        if "entry" not in case:
            continue
        entry = case["entry"]
        if entry == "run":
            entry = "via_plain"
        for row in case.get("histories", [case]):
            provider = FACTS["provider"]["default_controls"] | row["control_changes"]
            expected = row["expected"]
            for policy in ("keep", "replace"):
                if policy in expected:
                    yield case["id"], entry, row["inputs"], provider, policy, expected


class PatternScopeComposition(unittest.TestCase):
    def test_relocated_reference_matches_through_imported_helpers(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for path in (SOURCE, HERE / "choices.vive", HERE / "providers/word-group.vive",
                         reader.HERE / "provider.vive"):
                dst = root / path.relative_to(HERE.parent)
                dst.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(path, dst)
            provider = root / reader.PROVIDER.relative_to(HERE.parent)
            provider.parent.mkdir(parents=True)
            provider.write_text(reader.callbacks(FACTS["provider"]["default_controls"]))
            unit = request("emit-core-export", path=root / HERE.name / SOURCE.name,
                           entry="via_plain", outputDir=root)
            exported = root / "exported.vive"
            exported.write_text(unit["core"])
            for name, entry, inputs, controls, policy, expected in histories():
                with self.subTest(case=name, policy=policy, controls=controls):
                    provider.write_text(reader.callbacks(controls))
                    if entry in ("via_word", "via_mismatch"):
                        args = [*inputs, entry == "via_mismatch"]
                        entry = "via_word"
                    else:
                        args = [bool(inputs[0])]
                    result = request("run", path=exported, entry=entry,
                                     inputs=encode([*args, policy == "replace"]))["observation"]
                    answer = expected[policy]
                    if answer == ["Trap"]:
                        self.assertEqual(result, {"status": "err", "result": None})
                    else:
                        self.assertEqual(result, {"status": "ok", "result": {"tag": answer[0], "payload": answer[1:]}})

    def test_native_payload_checks_precede_fallback_and_finalization(self):
        with tempfile.TemporaryDirectory() as tmp:
            binaries = {}
            for name, entry, inputs, controls, policy, expected in histories():
                if entry not in binaries:
                    directory = Path(tmp) / entry
                    directory.mkdir()
                    imports = f'import "{os.path.relpath(SOURCE, directory)}" as s'
                    if entry in ("via_word", "via_mismatch"):
                        mismatch = "true" if entry == "via_mismatch" else "false"
                        call = f"s.via_word(s.Input(arg), s.Mode(spare), {mismatch}, policy == 1)"
                    else:
                        call = f"s.{entry}(arg == 1, policy == 1)"
                    binaries[entry] = reader.build(directory, reader.observe(imports, call))
                switches = ("open_refused", "open_code", "read_error_at", "read_code", "close_refused", "close_code")
                data = controls["bytes"]
                args = [*(inputs + [0])[:2], int(policy == "replace"), *(int(controls[k]) for k in switches),
                        len(data), *(data + [0, 0, 0])[:3]]
                with self.subTest(case=name, policy=policy, controls=controls):
                    got = json.loads(subprocess.check_output([binaries[entry], *map(str, args)]))
                    answer = expected[policy]
                    self.assertEqual(got["ok"], answer != ["Trap"])
                    if got["ok"]:
                        self.assertEqual(got["words"], [int(answer[0] == "Err"), answer[1], 0])
                    else:
                        self.assertEqual(got["outputs_after"], got["outputs_before"])
                    self.assertEqual(got["events"], expected["events"])
                    self.assertEqual([got[k] for k in FACTS["custody_order"]], expected["custody"])
                    self.assertEqual(got["physical"]["read_and_close_use_exact_opened_file"], bool(got["acquisitions"]))

    def test_unused_helper_and_consuming_edges_are_checked(self):
        source = SOURCE.read_text()
        for old, new, reason in [
            ("No => 0", "No => c.Total(n)", "unknown place 'n'"),
            ("c.fallback()?", "c.missing()?", "unknown procedure 'c.missing'"),
            ("prior := read_value(edit held)?", "prior := plain(flag)?\n  return prior", "'held' must be vacant"),
            ("return match read_reader(edit held)?", "invoke unwind held either\n  return match read_reader(edit held)?",
             "'held' is not definitely live"),
        ]:
            with self.subTest(new=new), self.assertRaisesRegex(Diagnostic, reason):
                request("inspect", path=SOURCE, source=source.replace(old, new, 1))
