"""Distinguish a predicate's false result from call refusal."""
import ctypes as c
import json
from pathlib import Path
import tempfile

from surface.tests.fixtures.packages import ROOT, PackageCase, workspace
from surface.tests.numeric.exports import Word, check_exports, workers
from surface.tools.native_frontend import Diagnostic, request

PACKET = ROOT / 'surface/tests/inference/numeric-predicates'
CONTROLS = PACKET / 'controls'
ROWS = json.loads((PACKET / 'EXPECTED.json').read_text())['contexts']


class NumericPredicates(PackageCase):
    def test_predicates_match_concrete_controls(self):
        for name in ('source-schemes', 'private-schemes', 'explicit'):
            path = CONTROLS / (name + '.vive')
            with tempfile.TemporaryDirectory() as work:
                lib = workers(Path(work), path, {row['source_entry'] for row in ROWS})
                for row in ROWS:
                    with self.subTest(source=name, case=row['id']):
                        entry, inputs = row['source_entry'], row['inputs']
                        check_exports(self, lib, entry, inputs, row['words'])
                        if row['outer']:
                            result = request('run', path=path, entry=entry, inputs=inputs)['observation']
                            self.assertEqual(result, {'status': 'ok', 'result': row['words'][0]})
                        else:
                            with self.assertRaisesRegex(Diagnostic, 'S_INPUT'):
                                request('run', path=path, entry=entry, inputs=inputs)

    def test_predicate_result_is_independent_of_the_call_status(self):
        direct = json.loads((PACKET / 'DIRECT_BOOL.json').read_text())['cases_from_EXPECTED']
        with workspace(PACKET, 'library', 'client_count', 'client_byte') as root:
            provider = root / 'library'
            self.invoke(root, 'pack', provider, '--no-summaries', '-o', root / 'predicate-library.vpkg')
            provider.rename(root / 'offline')
            for name in ('client_count', 'client_byte'):
                client, target = root / name, root / (name + '.so')
                self.invoke(root, 'build', client, '-o', target)
                lib = c.CDLL(str(target))
                for row in (r for r in ROWS if r['package'] == name):
                    calls = [(row['entry'], row['symbol'], int)]
                    if row['id'] in direct:
                        calls.append(('client.direct', 'vive_direct', bool))
                    for entry, symbol, ty in calls:
                        with self.subTest(case=row['id'], entry=entry):
                            call = getattr(lib, symbol)
                            call.restype = c.c_bool
                            out = Word(987654321)
                            ok = call(*map(Word, row['inputs']), c.byref(out))
                            self.assertEqual(ok, row['outer'])
                            self.assertEqual(out.value, row['words'][0] if ok else 987654321)
                            value = self.invoke(root, 'run', client, '--entry', entry,
                                '--inputs', json.dumps(row['inputs']), expected=0 if ok else 1)
                            if ok:
                                self.assertIs(type(value['result']), ty)
                                self.assertEqual(value['result'], ty(row['words'][0]))
                            else:
                                self.assertIn('S_INPUT', value)

    def test_each_variant_arm_has_a_boolean_result(self):
        for name in ('match-anchor', 'match-anchor-corrected'):
            path = CONTROLS / (name + '.vive')
            for tag, expected in (('Left', True), ('Right', False)):
                inputs = [{'tag': tag, 'payload': [1]}, 3]
                row = request('run', path=path, entry='run', inputs=inputs)['observation']
                self.assertIs(row['result'], expected)

    def test_boolean_result_does_not_constrain_an_absent_integer_type(self):
        for name, reason in (('bool-body-type-error', 'expects bool.*a != 0'),
                             ('bool-for-numeric', 'integer type'),
                             ('equal-range-nominals', 'Count.*Other'),
                             ('numeric-result-context', 'Count.*bool'),
                             ('only-bool-auxiliary', 'determines'),
                             ('zero-numeric-inputs', 'determines')):
            with self.subTest(name=name), self.assertRaisesRegex(Diagnostic, reason):
                request('check', path=CONTROLS / (name + '.vive'))
        for name, inputs, expected in (('ambiguous-literals', [], False),
                                       ('lexical-bool-existing', [2, 5], 2),
                                       ('lexical-bool-zero-existing', [], 0)):
            row = request('run', path=CONTROLS / (name + '.vive'), entry='run', inputs=inputs)['observation']
            self.assertIs(type(row['result']), type(expected))
            self.assertEqual(row['result'], expected)
        for name in ('fixed-domain-result', 'unused-private-predicate', 'unused-public-predicate'):
            request('check', path=CONTROLS / (name + '.vive'))

    def test_computed_arguments_keep_their_width_under_name_shadowing(self):
        path = CONTROLS / 'lexical-width.vive'
        for entry in ('run', 'typed'):
            for inputs, expected in (([1, 255], True), ([255, 1], False)):
                row = request('run', path=path, entry=entry, inputs=inputs)['observation']
                self.assertIs(row['result'], expected)
