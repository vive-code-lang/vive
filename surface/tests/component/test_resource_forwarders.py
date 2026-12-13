"""Public imports preserve private provider identity across forwarding calls."""
from pathlib import Path
import subprocess
import tempfile
import unittest

from surface.tests.modules.resources.replay import CORE, scripted
from surface.tests.native import Diagnostic, request
from surface.tests.resource_forwarding_fixtures import CORPUS, HERE, cases_for, fixture, inputs_for
from surface.tools import context, edit


class ResourceForwarders(unittest.TestCase):
    def test_imports_and_explicit_calls_preserve_nominal_results(self):
        def signatures(root):
            rows = request('signature', path=HERE / (root + '.vive'))['signatures']
            return {s['name']: (s['parameters'], s['success'])
                    for s in rows if s['public'] and s['name'] in CORPUS['entries']}

        aliases = signatures('alias')
        self.assertEqual(aliases, signatures('explicit'))
        self.assertEqual(aliases['ordinary'][0][0]['type'], 'w.Value')
        self.assertEqual(aliases['mirrored'][1][0]['type'], 'm.Report')
        request('check', path=HERE / 'held.vive')

    def test_bindings_obey_visibility_and_ranges(self):
        path = HERE / 'alias.vive'
        original = path.read_text()
        for change, reason in [
            (original.replace('(run)', '(run, finish as denied)'), 'finish'),
            (original.replace('(run)', '(run, open_outer as denied)'), 'open_outer'),
            (original.replace('flow: 0', 'flow: 5'), 'outside range'),
            (original.replace('flow: 0', 'flow: false'), 'bool'),
            (original + '\nfn wrong(flow:w.Flow, value:w.Value):m.Report => run(..)?\n', 'w.Report'),
        ]:
            with self.subTest(reason=reason), self.assertRaisesRegex(Diagnostic, reason):
                request('check', path=path, source=change)

    def test_chained_call_does_not_grant_authority_to_the_importer(self):
        source = HERE / 'observe.vive'
        command = [CORE / '.lake/build/bin/nativeC', 'export', source, 'chained', 'client']
        for grant in ([], ['--trust-foreign-module', HERE / 'alias.vive']):
            reply = subprocess.run(command + grant, capture_output=True, text=True)
            self.assertNotEqual(reply.returncode, 0)
            self.assertEqual(reply.stdout, '')
            self.assertIn('requires host trust', reply.stderr)
            self.assertIn('library.vive', reply.stderr)

    def test_chained_name_has_no_local_body_to_edit(self):
        with tempfile.TemporaryDirectory() as tmp:
            source, _ = fixture(Path(tmp))
            client = source.with_name('alias.vive')
            reply = context.inspect(client, 'chained', dependencies=True)
            functions = reply['functions']
            self.assertEqual(functions['bridge-alias.vive::ordinary']['calls'],
                             ['../resources/worker.vive::run'])
            self.assertNotIn('finish', functions)
            before = client.read_bytes()
            with self.assertRaises(edit.EditError) as caught:
                edit.apply(client, 'chained', reply['revision'], '=> w.run(0, value)?')
            self.assertEqual(caught.exception.code, 'E_ENTRY')
            self.assertEqual(before, client.read_bytes())

    def test_bound_entries_disagree_at_the_same_input(self):
        rows = {case['id']: case for case in cases_for('run')}
        calls = [('ordinary', rows['ordinary-value-five']), ('chained', rows['ordinary-value-five']),
                 ('inspected', rows['trap-flow-3'])]
        with tempfile.TemporaryDirectory() as tmp:
            source, provider = fixture(Path(tmp))
            scripted(source, provider, ((entry, inputs_for(entry, row), row) for entry, row in calls))


if __name__ == '__main__':
    unittest.main()
