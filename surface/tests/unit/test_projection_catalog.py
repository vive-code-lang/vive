"""Native projection checks with synthetic Core declaration metadata."""
from copy import deepcopy
from pathlib import Path
import tempfile
import unittest

from surface.tests.native import Diagnostic, Provider, check, load



PROVIDER = Path(__file__).resolve().parents[1] / 'host-ordering/algorithm/provider.vive'


def record(name, fields=()):
    return dict(name=name, params=[], resource=False, hostOwned=False, anchor=None,
                constructible=True, hostView=True, fields=list(fields))


def procedure(name='read_size', parameter='source', kind='Container'):
    return dict(name=name, params=[], keyParams=[], orderParams=[], formals=[
        dict(name=parameter, ty={'kind': 'host-record', 'name': kind}, entry=True,
             ok=True, err=True, valueInput=True, loanFrom=None),
        dict(name='answer', ty={'kind': 'word'}, entry=False, ok=True, err=False,
             valueInput=False, loanFrom=None)])


def interface():
    return dict(nominals=[record('Container')], procedures=[procedure()])


def fixture(names=('read_size',)):
    return ('module projection; domain Count=0..4294967295; sum Observation {Err,Ok(Count)}\n'
            'core {' + ','.join(names) + '}->Observation;\n'
            'pub run(view input:host Container)->Observation{return read_size(input);}')


def library(data=None, **flags):
    return Provider(PROVIDER, interface() if data is None else data,
                       experimental_word_outcomes=True, source_host_bindings=True, **flags)


class ProjectionCatalog(unittest.TestCase):
    def refused(self, data, *, provider=None):
        with self.assertRaises(Diagnostic) as caught:
            check(fixture(), library(data) if provider is None else provider, source_profile='readonly-bytes')
        self.assertEqual(caught.exception.code, 'S_LIBRARY')
        self.assertGreaterEqual(caught.exception.token.line, 1)

    def test_signature_uses_the_declared_result_and_provider_parameter(self):
        data = interface()
        original = deepcopy(data)
        program = check(fixture(), library(data), source_profile='readonly-bytes')
        fn = program.functions['read_size']
        self.assertFalse(fn['public'])
        self.assertEqual(fn['parameters'], [['source', {'host': 'Container'}]])
        self.assertEqual(fn['access'], {'source': 'view'})
        self.assertEqual(fn['result'], 'Observation')
        self.assertEqual(data, original)

    def test_refresh_uses_current_provider_parameter(self):
        provider = library()
        original = check(fixture(), provider, source_profile='readonly-bytes')
        provider.interface['procedures'][0]['formals'][0]['name'] = 'current'
        current = check(fixture(), provider, source_profile='readonly-bytes')
        self.assertEqual(current.functions['read_size']['parameters'], [['current', {'host': 'Container'}]])
        self.assertEqual(original.functions['read_size']['parameters'], [['source', {'host': 'Container'}]])

    def test_output_position_is_not_confused_with_input_parameter_order(self):
        data = interface()
        data['procedures'][0]['formals'].reverse()
        data['procedures'][0]['formals'][0]['name'] = 'return'
        program = check(fixture(), library(data), source_profile='readonly-bytes')
        self.assertEqual(program.functions['read_size']['parameters'], [['source', {'host': 'Container'}]])

    def test_group_is_rejected_as_a_whole_and_next_request_starts_clean(self):
        with self.assertRaises(Diagnostic) as caught:
            check(fixture(('read_size', 'absent')), library(), source_profile='readonly-bytes')
        self.assertEqual(caught.exception.code, 'S_LIBRARY')
        self.assertIn('read_size', check(fixture(), library(), source_profile='readonly-bytes').functions)

    def test_no_group_preserves_ordinary_core_function_and_needs_no_provider(self):
        plain = check('module plain; pub core()->Bool{return true;}')
        self.assertEqual(plain.functions['core']['result'], 'Bool')
        with self.assertRaises(Diagnostic):
            check(fixture(), source_profile='readonly-bytes')
        raw = Provider(PROVIDER, interface(), experimental_word_outcomes=True)
        self.refused(interface(), provider=raw)

    def test_exact_authority_and_schema_closure(self):
        for marker in (None, False, 1, 'true'):
            data = interface(); data['nominals'][0]['hostView'] = marker
            with self.subTest(marker=marker): self.refused(data)
        data = interface()
        data['nominals'][0]['fields'] = [{'name': 'child', 'ty': {'kind': 'host-record', 'name': 'Missing'}}]
        self.refused(data)
        data = interface(); data['nominals'][0]['constructible'] = False
        self.refused(data)

    def test_missing_nested_schema_points_to_the_imported_host_parameter(self):
        data = interface()
        data['nominals'].append(record('Batch', [dict(name='child', ty=dict(kind='host-record', name='Missing'))]))
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / 'entry.vive'
            root.write_text('module entry; import helpers; pub run()->Bool { return true; }')
            (root.parent / 'helpers.vive').write_text(
                'module helpers;\n'
                'pub inspect(view first:host Container,\n'
                '            view other:host Batch)->Bool { return true; }')
            with self.assertRaisesRegex(Diagnostic, 'Missing') as caught:
                load(root, library(data))
            site = caught.exception.token
            self.assertEqual((site.source, site.line, site.text), ('helpers.vive', 3, 'Batch'))

    def test_input_and_output_boolean_masks_are_exact(self):
        edits = [(0, 'entry', 1), (0, 'ok', False), (0, 'err', False),
                 (0, 'valueInput', False), (0, 'valueInput', 1), (1, 'entry', True),
                 (1, 'ok', False), (1, 'err', True), (1, 'valueInput', True), (1, 'valueInput', 0)]
        for index, key, value in edits:
            data = interface(); data['procedures'][0]['formals'][index][key] = value
            with self.subTest(index=index, key=key, value=value): self.refused(data)

    def test_wrong_kinds_extra_formals_origins_and_generic_shapes_refuse(self):
        for ty in ({'kind': 'word'}, {'kind': 'span'}, {'kind': 'nominal', 'name': 'Container', 'arguments': []}):
            data = interface(); data['procedures'][0]['formals'][0]['ty'] = ty
            self.refused(data)
        for field in ('loanFrom', 'loanFromAny', 'pairedFrom'):
            data = interface(); data['procedures'][0]['formals'][0][field] = ['other']
            self.refused(data)
        for field in ('params', 'keyParams', 'orderParams', 'finiteDomains'):
            data = interface(); data['procedures'][0][field] = ['T']
            self.refused(data)
        data = interface(); data['procedures'][0]['formals'].append(deepcopy(data['procedures'][0]['formals'][0]))
        self.refused(data)
        data = interface(); data['procedures'].append(deepcopy(data['procedures'][0]))
        self.refused(data)

    def test_representable_unique_parameter_names_and_malformed_rows(self):
        for name in ('return', 'a.b', '', 3):
            data = interface(); data['procedures'][0]['formals'][0]['name'] = name
            self.refused(data)
        data = interface(); data['procedures'][0]['formals'][1]['name'] = 'source'
        self.refused(data)
        for data in ({}, {'procedures': [None], 'nominals': []}, {'procedures': [], 'nominals': []}):
            self.refused(data)


if __name__ == '__main__':
    unittest.main()
