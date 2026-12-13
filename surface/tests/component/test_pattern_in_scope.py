"""Exercise selected payloads and consuming cleanup with the independently authored reader cases."""
from importlib import import_module
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from surface.tools.json_wire import encode
from surface.tools.native_frontend import Diagnostic, request

client = import_module("surface.tests.pattern-in-scope.check")
HERE = client.HERE


def callbacks(control):
    """Model the replies for a single read. The native observer checks the actual event order."""
    opened = f"fail {control['open_code']}" if control["open_refused"] else "return Reader(1), 0"
    read = f"fail {control['read_code']}" if control["read_error_at"] else f"return {control['bytes'][0]}"
    close = ("fail " if control["close_refused"] else "return ") + str(control["close_code"])
    return f"""pub resource Reader handle:word

pub fn open_reader() -> owner:Reader, data:word ! data
  {opened}

pub fn read_reader(edit owner:Reader) -> data:word ! data
  {read}

pub fn close_reader(take owner:Reader) -> data:word ! data
  unpack owner _
  {close}
"""


class PatternInScope(unittest.TestCase):
    def test_typed_results_and_refusals_with_scripted_callbacks(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / HERE.name
            root.mkdir()
            provider = Path(tmp) / client.PROVIDER.relative_to(HERE.parent)
            provider.parent.mkdir(parents=True)
            for file in ("provider.vive", "readers.vive"):
                shutil.copyfile(HERE / file, root / file)
            for (form, _), rows in client.groups().items():
                for row in rows:
                    provider.write_text(callbacks(row["provider"]))
                    arg, = row["inputs"]
                    if form == "prefix":
                        arg = bool(arg)
                    for policy, facts in row["expected"].items():
                        with self.subTest(case=row["id"], form=form, policy=policy):
                            result = request("run", path=str(root / "readers.vive"), entry=form,
                                             inputs=encode([arg, policy == "replace"]))["observation"]
                            answer = facts["answer"]
                            if answer == ["Trap"]:
                                self.assertEqual(result, {"status": "err", "result": None})
                            else:
                                tag, payload = answer
                                result_type = bool if form == "bool_payload" and tag == "Ok" else int
                                self.assertEqual(result, {"status": "ok", "result": {"tag": tag, "payload": [payload]}})
                                self.assertIs(type(result["result"]["payload"][0]), result_type)

    def test_only_the_callback_declarations_grant_native_trust(self):
        with tempfile.TemporaryDirectory() as tmp:
            source = Path(tmp) / "call.vive"
            source.write_text(client.adapter(tmp, "binding", "Wide(arg)", "keep"))
            command = [client.CORE / ".lake/build/bin/nativeC", "export", source, "observed", "vive_loop"]
            for grant in ([], ["--trust-foreign-module", source], ["--trust-foreign-module", HERE / "provider.vive"]):
                result = subprocess.run([*command, *grant], text=True, capture_output=True)
                self.assertNotEqual(result.returncode, 0)
                self.assertFalse(result.stdout)
                self.assertIn("requires host trust for declaring module", result.stderr)
                self.assertIn(str(client.PROVIDER), result.stderr)

    def test_binding_and_cleanup_must_respect_each_branch(self):
        source = HERE / "readers.vive"
        text = source.read_text()
        end = "on fail fail\n  return settle(move held, Reply.Ok(value), replace)?"
        edits = [
            ("read_reader(edit held)?", "read_reader(held)?", "edit reader"),
            ("value = byte", "value = held", "expected Byte, found Reader"),
            ("prior := Reply.Err(Code(wide))", "prior := Reply.Err(Code(byte))", "unknown place 'byte'"),
            (end, "on fail fail\n  invoke unwind held either\n  return settle(move held, Reply.Ok(value), replace)?",
             "not definitely live"),
            (end, "on fail fail\n  return Reply.Ok(value)", "must be vacant"),
            (end, "return settle(move held, Reply.Ok(value), replace)?", "ownership states"),
        ]
        for old, new, reason in edits:
            with self.subTest(reason=reason), self.assertRaisesRegex(Diagnostic, reason):
                request("inspect", path=str(source), source=text.replace(old, new, 1))

    def test_unused_private_helper_cannot_edit_a_borrowed_reader(self):
        extra = """
fn stale(held:Reader):Reply
  return read_reader(edit held)?
"""
        source = HERE / "readers.vive"
        with self.assertRaisesRegex(Diagnostic, "edit reader"):
            request("inspect", path=str(source), source=source.read_text() + extra)
