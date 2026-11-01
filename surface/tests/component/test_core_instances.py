"""Declaration projection controls, independent of the source parser/emitter."""
from copy import deepcopy
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from compiler.core_calls import CoreLibrary
from compiler.core_instances import select

PROVIDER = Path(__file__).parents[1] / 'resources/owned/library.vive'
PARAM = {'kind': 'parameter', 'name': 'T'}


def interface():
    return {'nominals': [], 'procedures': [{
        'name': 'finish', 'params': ['T'], 'keyParams': [], 'orderParams': [],
        'formals': [{'name': 'owner', 'ty': {'kind': 'buffer', 'element': PARAM},
                     'loanFrom': None, 'entry': True, 'ok': False, 'err': False}]}]}


def bind(data=None, name='finish', arguments=('word',)):
    return select(CoreLibrary(PROVIDER, data or interface()), name, arguments)


class CoreInstances(unittest.TestCase):
    def test_projection_preserves_source_and_physical_facts(self):
        data = interface(); before = deepcopy(data)
        instance = bind(data)
        self.assertEqual(data, before)
        self.assertEqual(instance.callee, 'finish<word>')
        self.assertEqual(instance.terminal_type(),
                         ({'kind': 'buffer', 'element': {'kind': 'word'}}, 'buffer<word>'))
        self.assertEqual(instance.procedure['formals'][0]['entry'], True)
        self.assertEqual(instance.procedure['formals'][0]['err'], False)

    def test_opaque_generic_representation_is_closed(self):
        data = interface()
        data['nominals'] = [dict(name='Queue', params=['X'], hostOwned=False,
                                constructible=False, anchor=None)]
        data['procedures'][0]['formals'][0]['ty'] = dict(kind='nominal', name='Queue', arguments=[PARAM])
        self.assertEqual(bind(data).terminal_type()[1], 'Queue<word>')
        for field, value in [('hostOwned', True), ('constructible', True),
                             ('anchor', {'kind': 'word'}), ('pairedRoots', []), ('params', [])]:
            bad = deepcopy(data); bad['nominals'][0][field] = value
            with self.subTest(field=field), self.assertRaises(ValueError):
                bind(bad).owner_type()

    def test_target_and_type_argument_refusals(self):
        for name, args in [('absent', ('word',)), ('surface_export', ()),
                           ('finish', ()), ('finish', ('word', 'word')),
                           ('finish', ('Item',)), ('finish<word>', ('word',))]:
            with self.subTest(name=name, args=args), self.assertRaises(ValueError):
                bind(name=name, arguments=args)
        for field in ('keyParams', 'orderParams'):
            data = interface(); data['procedures'][0][field] = ['T']
            with self.subTest(field=field), self.assertRaises(ValueError):
                bind(data)

    def test_nonterminal_or_borrowed_owner_refuses(self):
        for field, value in [('ok', True), ('err', True), ('entry', False),
                             ('loanFrom', 'root'), ('loanFromAny', []), ('pairedFrom', [])]:
            data = interface(); data['procedures'][0]['formals'][0][field] = value
            with self.subTest(field=field), self.assertRaises(ValueError):
                bind(data).terminal_type()
        data = interface()
        data['procedures'][0]['formals'].append(dict(name='extra',ty={'kind':'word'},
                                                   entry=True,ok=True,err=True,loanFrom=None))
        with self.assertRaises(ValueError): bind(data).terminal_type()

    def test_finite_family_constraint_cannot_be_erased_by_word_substitution(self):
        # The experimental Core float family is not a word-polymorphic helper.
        # Reject even a proposed word-containing family until its profile exists.
        for domain in ({'T': ['f32', 'f64']}, {'T': ['word', 'f64']},
                       {'T': []}, None, []):
            data = interface(); data['procedures'][0]['finiteDomains'] = domain
            before = deepcopy(data)
            with self.subTest(domain=domain), self.assertRaisesRegex(ValueError, 'finite-domain'):
                bind(data)
            self.assertEqual(data, before)
        data = interface(); data['procedures'][0]['finiteDomains'] = {}
        self.assertEqual(bind(data).callee, 'finish<word>')

    def test_unresolved_or_nested_owner_representation_refuses(self):
        data = interface(); data['procedures'][0]['formals'][0]['ty']['element'] = dict(kind='parameter',name='Other')
        with self.assertRaises(ValueError): bind(data)
        data = interface(); data['procedures'][0]['formals'][0]['ty']['element'] = dict(kind='buffer',element=PARAM)
        with self.assertRaises(ValueError): bind(data).owner_type()


if __name__ == '__main__':
    unittest.main()
