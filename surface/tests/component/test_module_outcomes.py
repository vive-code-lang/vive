"""Imported variants retain their identity, case order and lexical helpers."""
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from surface.tests.native import Diagnostic, request
from surface.tools import context


HERE = Path(__file__).resolve().parents[1] / 'modules/outcomes'
ROOT = HERE.parents[3]


def selected(path, *flags):
    output = subprocess.check_output([ROOT/'vive', 'core-api', path, '--select', 'direct', *flags])
    return json.loads(output)


class ModuleOutcomes(unittest.TestCase):
    def test_scalar_helper_can_consume_the_outcome_that_names_it(self):
        path = HERE/'entry.vive'
        functions = context.inspect(path, 'extract', dependencies=True)['functions']
        self.assertEqual(set(functions['extract']['calls']), {'Fault', 'outcomes.vive::inferred'})
        sig, = request('signature', path=path, entry='Fault')['signatures']
        self.assertEqual(sig['parameters'][0]['type'], 'a.Report')
        self.assertEqual(request('run', path=path, entry='extract', inputs=[6])['observation']['result'], 6)

    def test_nested_constructor_and_lexical_helper_ignore_declaration_order(self):
        header = 'pub domain N = 0..=7\npub variant Report = Value v:N | Empty derive copy forget\n'
        functions = [
            'fn work(n:N):Report => accept(Report.Value(n))?',
            'fn accept(r:Report):Report => r',
            'fn Value(val r:Report):N\n  match r\n    Value(n) => return n\n    Empty => return 0',
            'pub fn run(n:N):N => Value(work(n)?)?',
        ]
        for order in (functions, list(reversed(functions))):
            source = header + '\n'.join(order)
            got = request('run', path='sample.vive', source=source, entry='run', inputs=[5])
            self.assertEqual(got['observation']['result'], 5)

    def test_qualified_cases_and_same_named_workers_keep_their_targets(self):
        source = """variant Report = Value payload:word derive copy forget
fn Value(n:word):Report => Report.Value(n + 1)
fn read(val report:Report):word
  match report
    Value(v) => return v
fn direct(n:word):Report => Report.Value(n)
pub fn probe(n:word) -> initial changed nested returned fresh explicit:word
  item:Report := Report.Value(n)
  first := read(item)?
  item = Report.Value(n)?
  local := Value(n)?
  invoke Value(n, from_call) ?
  return first, read(item)?, read(Report.Value(n))?, read(direct(n)?)?, read(local)?, read(from_call)?
"""
        got = request('run', path='sample.vive', source=source, entry='probe', inputs=[2])
        self.assertEqual(got['observation']['result'], [2, 2, 2, 2, 3, 3])

    def test_case_name_belongs_to_the_author_of_a_fragment_argument(self):
        files = {"provider.vive": """pub variant Report = Empty | Value n:word derive copy forget
pub fragment Fill(place dst, syntax F=Value)
  dst = {F}(7)?
"""}
        source = """import provider (Report, Fill)
fn Value(n:word):Report => Report.Empty()
pub fn probe():word
  let item:Report
  expand Fill(item)
  return word(item.tag)
"""
        for arg, tag in (("item", 1), ("item, `Value`", 0)):
            got = request("run", path="app.vive", files=files, source=source.replace("Fill(item)", f"Fill({arg})"),
                          entry="probe")
            self.assertEqual(got["observation"]["result"], tag)
        with self.assertRaises(Diagnostic) as caught:
            request("check", path="app.vive", files=files, source=source.replace("Fill(item)", "Fill(item, Value)"))
        self.assertIn("ambiguous 'Value'", caught.exception.message)

    def test_private_receiver_and_variant_qualifier(self):
        source = """methods build as Full
variant Choice = Empty | Full n:word derive copy forget
fn build(self:word, n:word):Choice => Choice.Empty()
fragment Fill(place dst)
  Choice := 2
  dst = Choice.Full(7)?
pub fn probe():word
  let item:Choice
  expand Fill(item)
  return word(item.tag)
"""
        with self.assertRaises(Diagnostic) as caught:
            request("check", path="app.vive", source=source)
        self.assertIn("ambiguous 'Choice.Full'", caught.exception.message)
        explicit = source.replace("Choice.Full", ".Full")
        got = request("run", path="app.vive", source=explicit, entry="probe")
        self.assertEqual(got["observation"]["result"], 1)
        renamed = source.replace("  Choice :=", "  value :=")
        for expr, tag in (("Choice.Full", 1), ("value.Full", 0)):
            got = request("run", path="app.vive", source=renamed.replace("Choice.Full", expr), entry="probe")
            self.assertEqual(got["observation"]["result"], tag)

    def test_qualified_nominals_and_lexical_payload_calls(self):
        path = HERE/'entry.vive'
        rows = {r['name']: r for r in request('signature', path=path)['signatures']}
        self.assertEqual(rows['direct']['success'][0]['type'], 'a.Report')
        self.assertEqual(rows['other']['success'][0]['type'], 'c.Report')
        for root in (path, HERE/'clean.vive'):
            for name, payload in (('direct', 4), ('diamond', 4), ('inferred', 3), ('qualified', 3)):
                result = request('run', path=root, entry=name, inputs=[3])['observation']['result']
                self.assertEqual(result, {'tag': 'Value', 'payload': [payload]})

    def test_lookup_failures_identify_the_defining_file(self):
        for case in json.loads((HERE/'lookup.json').read_text())['cases']:
            with self.subTest(case=case['id']):
                with self.assertRaises(Diagnostic) as caught:
                    request('check', path=HERE/'entry.vive', source=case['source'], files=case['files'])
                self.assertEqual(caught.exception.code, case['diagnostic'])
                self.assertEqual(Path(caught.exception.token.source).name, case['at'])
                self.assertIn(case['mentions'], caught.exception.message)

    def test_selected_interface_contains_only_the_result_and_its_payloads(self):
        interface = selected(HERE/'entry.vive', '--within')
        report, = interface['nominals']
        self.assertEqual(report['name'], 'a.Report')
        self.assertEqual([(case['name'], [t['name'] for t in case['payload']]) for case in report['alternatives']],
                         [('Value', ['a.N']), ('Fault', ['a.Code']), ('Pair', ['a.Code', 'a.Code']), ('Empty', [])])

    def test_relocation_and_aliases_keep_case_order(self):
        expected = selected(HERE/'entry.vive')
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for path in HERE.glob('*.vive'):
                shutil.copyfile(path, root/path.name)
            entry = root/'entry.vive'
            entry.write_text(entry.read_text().replace('outcomes as a\n', 'outcomes as z\n').replace('a.', 'z.'))
            self.assertEqual(selected(entry), expected)
            dependency = root/'outcomes.vive'
            source = dependency.read_text()
            dependency.write_text(source.replace('n + 1', 'n'))
            self.assertEqual(selected(entry), expected)
            dependency.write_text(source.replace('Value value:N | Fault code:Code', 'Fault code:Code | Value value:N'))
            self.assertNotEqual(selected(entry), expected)
            run = request('run', path=root/'observe.vive', entry='direct', inputs=[3])
            self.assertEqual(run['observation']['result'], [1, 4, 0])

    def test_public_call_can_forward_a_private_variant_and_payload(self):
        files = {'secret.vive': """domain Small = 0..=3
variant Private = Stored value:Small derive copy forget
pub variant Envelope = Box item:Private derive copy forget
pub fn hide(x:word):Private => Stored(Small(x))
pub fn reveal(val e:Envelope):word
  match e
    Box(item) =>
      match item
        Stored(n) => return word(n)
"""}
        source = 'import secret (Envelope)\npub fn run(x:word):word => secret.reveal(Envelope.Box(secret.hide(x)?))?'
        fields = dict(path='client.vive', files=files)
        self.assertEqual(request('run', **fields, source=source, entry='run', inputs=[3])['observation']['result'], 3)
        self.assertEqual(request('run', **fields, source=source, entry='run', inputs=[4])['observation']['status'], 'err')
        with self.assertRaises(Diagnostic) as caught:
            request('check', **fields, source=source.replace('(Envelope)', '(Envelope, Private)'))
        self.assertIn('Private', caught.exception.message)

    def test_public_nested_input_round_trips_an_imported_variant(self):
        source = """import outcomes as a
pub variant Outer = Box item:a.Report derive copy forget
pub fn run(val item:Outer):Outer => item
"""
        value = {'tag': 'Box', 'payload': [{'tag': 'Pair', 'payload': [1, 0]}]}
        got = request('run', path=HERE/'entry.vive', source=source, entry='run', inputs=[value])
        self.assertEqual(got['observation']['result'], value)


if __name__ == '__main__':
    unittest.main()
