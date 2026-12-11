"""Independent Source controls for frozen0c1107573 one-hop host fields.

The native frontend reads the captured Core declarations. Provider execution is
covered by the separate runtime fixtures.
"""
from contextlib import contextmanager
from copy import deepcopy
import hashlib
import json
from pathlib import Path
import re
import tempfile
import unittest
from unittest.mock import patch

from surface.tests.native import Diagnostic, Provider, bind_inputs, export, load
from surface.tools import context

ROOT = Path(__file__).resolve().parents[3]
HERE = ROOT / 'surface/tests/host-fields'
CAPTURE = HERE / 'provider-interface.json'


def source_for(row):
    text = (HERE / row['source']).read_text()
    for old, new in row.get('replace_once', []):
        if text.count(old) != 1:
            raise ValueError('literal replacement must match once: ' + repr(old))
        text = text.replace(old, new)
    return text + row.get('append', '')


def expected_api(cases, module, entry):
    value = {'profile': cases['api']['profile'], 'module': module,
             'domains': cases['api']['selected_domains'],
             'hosts': [cases['host_schema'][0]],
             'functions': {entry: cases['api']['selected_function']}}
    raw = json.dumps(value, sort_keys=True, separators=(',', ':')).encode()
    return {**value, 'fingerprint': hashlib.sha256(raw).hexdigest()}


class HostFields(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cases = json.loads((HERE / 'CASES.json').read_text())
        cls.interface = json.loads(CAPTURE.read_text())

    def setUp(self):
        guard = patch('surface.tools.core_interface.read_projection',
                      side_effect=AssertionError('Source-only test queried a provider'))
        guard.start()
        self.addCleanup(guard.stop)

    @contextmanager
    def checked(self, text, metadata=None):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / 'source.vive').write_text(text)
            library = Provider.for_source(HERE / 'provider.vive',
                                             deepcopy(self.interface if metadata is None else metadata), root)
            yield load(root / 'source.vive', library, source_profile='readonly-bytes')

    def test_fourteen_manual_rows_and_separate_native_callback_forecasts_remain_frozen(self):
        self.assertEqual(len(self.cases['behaviors']), 14)
        self.assertEqual([r['expected']['value'] for r in self.cases['behaviors']],
                         [2, 3, 17, 18, None, None, None, 0, 0, 4, 15, 35, None, 0])
        self.assertEqual(self.cases['domains']['Count'], [2, 17])
        for row in self.cases['behaviors']:
            expected = row['expected']
            if expected['status'] == 'trap':
                self.assertEqual(expected['physical_output'], 987654321)
                self.assertEqual(row['expected_reference']['outputs'], [])
            if row['inputs'] == [0]:
                self.assertEqual(row['expected_native_callback_trace'], [])
        effects = self.cases['native_only_effect_controls']
        self.assertEqual([r['expected']['value'] for r in effects], [10, None])
        self.assertEqual(effects[0]['expected_callback_trace'],
                         ['Row.value=2', 'Row.value=7', 'Row.ready=true'])
        self.assertEqual(effects[1]['expected_callback_trace'], ['Row.value=2', 'Row.value=18'])
        self.assertEqual(len(self.cases['refused']), 9)
        self.assertEqual(len(self.cases['authority_controls']), 5)
        for row in self.cases['refused']:
            self.assertIn('module field_reads;', source_for(row))
        # No runtime values, native callback events or raw sentinels observed here.

    def test_captured_core_schema_keeps_exact_nominal_and_leaf_contracts(self):
        self.assertEqual([n['name'] for n in self.interface['nominals']], ['Row', 'Neighbor'])
        for nominal in self.interface['nominals']:
            self.assertIs(nominal['hostView'], True)
            self.assertEqual(nominal['fields'], [
                {'name': 'value', 'ty': {'kind': 'word'}},
                {'name': 'ready', 'ty': {'kind': 'bool'}}])
        self.assertEqual([p['name'] for p in self.interface['procedures']], ['read_value', 'read_ready'])
        for procedure in self.interface['procedures']:
            root, result = procedure['formals']
            self.assertIs(root['valueInput'], True)
            self.assertEqual(root['ty'], {'kind': 'host-record', 'name': 'Row'})
            self.assertIs(root['entry'], True)
            self.assertIs(root['ok'], True)
            self.assertIs(root['err'], True)
            self.assertIs(result['entry'], False)
            self.assertIs(result['ok'], True)
            self.assertIs(result['err'], False)
        # Core word metadata deliberately carries no Source Count2..17 guarantee.

    def test_selected_direct_and_accessor_apis_keep_signature_only_host_closure(self):
        for source, module in [('candidate.vive', 'field_reads'), ('accessor.vive', 'field_accessors')]:
            with self.subTest(source=source), self.checked((HERE / source).read_text()) as checked:
                for entry in ('run', 'repeated'):
                    self.assertEqual(checked.api(entry), expected_api(self.cases, module, entry))
                    self.assertNotIn('Count', checked.api(entry)['domains'])
                self.assertEqual(set(checked.api()['functions']), {'run', 'repeated'})
                self.assertEqual(checked.api()['hosts'], [row for row in self.cases['host_schema']
                    if row['name'] in self.cases['api']['selected_hosts']])
                self.assertIsInstance(json.dumps(checked.api()), str)

    def test_context_keeps_conversion_domains_and_only_relevant_nominal_roots(self):
        with self.checked((HERE / 'candidate.vive').read_text()) as checked:
            for entry in ('run', 'repeated'):
                view = context.describe(checked, entry, dependencies=True)
                self.assertEqual(view['hosts'], self.cases['host_schema'][:1])
                self.assertEqual(view['domains'], self.cases['domains'])
                self.assertEqual(view['functions'][entry]['parameters'],
                                 [['row', {'host': 'Row'}, 'view'], ['gate', 'Bool']])
                self.assertEqual(view['functions'][entry]['result'], 'Wide')
                self.assertIsInstance(json.dumps(view), str)
            neighbor = context.describe(checked, 'neighbor_value')
            self.assertEqual(neighbor['hosts'], self.cases['host_schema'][1:])
            self.assertEqual(neighbor['domains'], self.cases['domains'])

    def test_both_lowerers_preserve_bounded_maps_and_distinct_authored_read_sites(self):
        for source in ('candidate.vive', 'accessor.vive'):
            with self.subTest(source=source), self.checked((HERE / source).read_text()) as checked:
                for entry, reads in [('run', 1), ('repeated', 2)]:
                    for strategy in ('inline', 'shared'):
                        with self.subTest(entry=entry, strategy=strategy):
                            core, mapping = export(checked, entry, calls=strategy)
                            self.assertTrue(core.startswith('import '))
                            self.assertTrue(mapping)
                            for position in mapping:
                                self.assertIs(type(position['core_line']), int)
                                self.assertGreaterEqual(position['core_line'], 1)
                                self.assertLessEqual(position['core_line'], len(core.splitlines()))
                                self.assertGreaterEqual(position['line'], 1)
                                self.assertGreaterEqual(position['column'], 1)
                            if source == 'candidate.vive':
                                self.assertEqual(len(re.findall(r'(?m)^\s*field\s+\S+\s+\S+\s+Row\.value\s*$', core)), reads)
                                self.assertEqual(len(re.findall(r'(?m)^\s*field\s+\S+\s+\S+\s+Row\.ready\s*$', core)), 1)
        # These are authored Core read sites, not physical native load counters.

    def test_annotated_host_read_keeps_both_domain_bounds(self):
        source = (HERE / 'candidate.vive').read_text()
        typed = source.replace('value := Count(row.value)', 'value:Count := row.value')
        with self.checked(source) as explicit, self.checked(typed) as implicit:
            self.assertEqual(export(implicit, 'run')[0], export(explicit, 'run')[0])

    def test_host_access_requires_the_exact_schema_and_a_numeric_domain(self):
        for row in self.cases['refused']:
            with self.subTest(case=row['id']):
                # The original binding uses Wide later. Its arithmetic variant selects Count.
                domain = {'N01-raw-word-binding': 'Wide', 'N02-conversion-around-arithmetic': 'Count'}.get(row['id'])
                if domain:
                    source = source_for(row)
                    control = source.replace('row.value', f'{domain}(row.value)', 1)
                    with self.checked(source) as direct, self.checked(control) as explicit:
                        self.assertEqual(export(direct, 'run')[0], export(explicit, 'run')[0])
                    continue
                with self.assertRaises(Diagnostic) as caught:
                    with self.checked(source_for(row)):
                        pass
                code = {'N05-word-as-bool': 'S_TYPE', 'N09-resource-mixture': 'S_RESOURCE'}
                self.assertEqual(caught.exception.code, code.get(row['id'], row['expected_code']))
                self.assertGreaterEqual(caught.exception.token.line, 1)
                self.assertGreaterEqual(caught.exception.token.column, 1)

    def test_missing_false_malformed_or_ordinary_schema_cannot_authorize_field_reads(self):
        for control in self.cases['authority_controls']:
            data = deepcopy(self.interface)
            row = next(n for n in data['nominals'] if n['name'] == 'Row')
            identity = control['id']
            if identity.startswith('A01'):
                row.pop('hostView')
            elif identity.startswith('A02'):
                row['hostView'] = False
            elif identity.startswith('A03'):
                row['hostView'] = 1
            elif identity.startswith('A04'):
                data['nominals'].remove(row)
            elif identity.startswith('A05'):
                row.pop('hostView')
                row.pop('hostOwned', None)
            else:
                self.fail('unrecognized frozen authority control')
            with self.subTest(case=identity):
                with self.assertRaises(Diagnostic) as caught:
                    with self.checked((HERE / 'candidate.vive').read_text(), data):
                        pass
                self.assertEqual(caught.exception.code, control['expected_code'])

        data = deepcopy(self.interface)
        row = next(n for n in data['nominals'] if n['name'] == 'Row')
        value = next(field for field in row['fields'] if field['name'] == 'value')
        value['ty']['width'] = 64
        with self.subTest(case='unexpected-word-width'):
            with self.assertRaises(Diagnostic) as caught:
                with self.checked((HERE / 'candidate.vive').read_text(), data):
                    pass
            self.assertEqual(caught.exception.code, 'S_TYPE')

    def test_standalone_word_transport_still_cannot_consume_a_host_root(self):
        with self.checked((HERE / 'candidate.vive').read_text()) as checked:
            for entry in ('run', 'repeated'):
                with self.subTest(entry=entry):
                    with self.assertRaises(Diagnostic) as caught:
                        bind_inputs(checked, entry, [])
                    self.assertEqual(caught.exception.code, 'S_VIEW')


if __name__ == '__main__':
    unittest.main()
