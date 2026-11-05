"""Synthetic metadata/AST helper controls; no query or language qualification."""
from copy import deepcopy
from pathlib import Path
from types import SimpleNamespace
import unittest

from surface.compiler.core_calls import CoreLibrary
from surface.compiler.model import Diagnostic, Function, HostType, Token, Type
from surface.compiler.projection_catalog import expand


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


def fixture(names=('read_size',), result='Observation'):
    members = tuple(Token(name, 4, 7 + index * 12, 'fixture.vive') for index, name in enumerate(names))
    parser = SimpleNamespace(core_projection_groups=[dict(members=members, result=result,
        start=Token('core', 4, 1, 'fixture.vive'), end=Token(';', 4, 50, 'fixture.vive'))])
    functions = {token.text: Function(token.text, token, False, [], result, None) for token in members}
    return parser, functions


def library(data=None, **flags):
    return CoreLibrary(PROVIDER, interface() if data is None else data,
                       experimental_word_outcomes=True, source_host_bindings=True, **flags)


class ProjectionCatalog(unittest.TestCase):
    def refused(self, data, *, provider=None):
        parser, functions = fixture()
        original = functions['read_size']
        if provider is None:
            provider = library()
            provider.interface = data  # Exercise the consumer boundary, not constructor preconditions.
        with self.assertRaises(Diagnostic) as caught:
            expand(parser, functions, provider)
        self.assertEqual(caught.exception.code, 'S_LIBRARY')
        self.assertIs(caught.exception.token, parser.core_projection_groups[0]['members'][0])
        self.assertIs(functions['read_size'], original)

    def test_fresh_signature_retains_explicit_result_without_magic_names(self):
        parser, functions = fixture()
        data = interface(); before = deepcopy(data)
        expand(parser, functions, library(data))
        fn = functions['read_size']
        self.assertFalse(fn.public)
        self.assertEqual([(a.text, b.text) for a, b in fn.params], [('source', 'Container')])
        self.assertEqual(fn.annotations, {'source': HostType('Container')})
        self.assertEqual(fn.modes, {'source': 'view'})
        self.assertEqual(fn.result, 'Observation')
        self.assertEqual((fn.body, fn.core_target, fn.parameter_types, fn.bindings), (None, None, [], []))
        self.assertEqual(fn.projection_origin['start'], {'line': 4, 'column': 1, 'source': 'fixture.vive'})
        self.assertEqual(data, before)

    def test_refresh_replaces_checked_state_and_uses_current_metadata(self):
        parser, functions = fixture()
        provider = library()
        expand(parser, functions, provider)
        previous = functions['read_size']
        previous.parameter_types.append(Type('Old'))
        previous.bindings.append(object())
        previous.annotations['source'] = HostType('Old')
        provider.interface['procedures'][0]['formals'][0]['name'] = 'current'
        expand(parser, functions, provider)
        current = functions['read_size']
        self.assertIsNot(current, previous)
        self.assertEqual(current.parameter_types, [])
        self.assertEqual(current.bindings, [])
        self.assertEqual(current.annotations, {'current': HostType('Container')})
        self.assertEqual(parser.core_projection_groups[0]['result'], 'Observation')

    def test_output_position_is_not_confused_with_input_parameter_order(self):
        data = interface(); data['procedures'][0]['formals'].reverse()
        # Output names are Core-only and do not become Source parameters.
        data['procedures'][0]['formals'][0]['name'] = 'return'
        parser, functions = fixture()
        expand(parser, functions, library(data))
        self.assertEqual(functions['read_size'].params[0][0].text, 'source')

    def test_group_failure_does_not_partially_replace_earlier_stubs(self):
        parser, functions = fixture(('read_size', 'absent'))
        originals = dict(functions)
        with self.assertRaises(Diagnostic): expand(parser, functions, library())
        self.assertTrue(all(functions[name] is fn for name, fn in originals.items()))

    def test_no_group_preserves_ordinary_core_function_and_needs_no_provider(self):
        token = Token('core', 1, 1)
        fn = Function('core', token, False, [], 'N', [])
        functions = {'core': fn}
        expand(SimpleNamespace(), functions, None)
        self.assertIs(functions['core'], fn)
        parser, stubs = fixture()
        with self.assertRaises(Diagnostic): expand(parser, stubs, None)
        raw = CoreLibrary(PROVIDER, interface(), experimental_word_outcomes=True)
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
