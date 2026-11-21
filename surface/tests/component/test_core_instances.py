"""Check concrete Core instance selection through a Source finalizer prototype."""
from copy import deepcopy
from pathlib import Path
import unittest

from surface.tests.native import Diagnostic, Provider, check

PROVIDER = Path(__file__).parents[1] / 'resources/owned/library.vive'
PARAM = {'kind': 'parameter', 'name': 'T'}


def interface():
    return {'nominals': [], 'procedures': [{
        'name': 'finish', 'params': ['T'], 'keyParams': [], 'orderParams': [],
        'formals': [{'name': 'owner', 'ty': {'kind': 'buffer', 'element': PARAM},
                     'loanFrom': None, 'entry': True, 'ok': False, 'err': False}]}]}


def bind(data=None, name='finish', arguments=('word',)):
    target = name + ('[' + ','.join(arguments) + ']' if arguments else '')
    source = f"""module instance;
domain Done=0..0;
resource Ticket using release;
release(take owner:Ticket)->Result[Done,Done] = {target};
pub identity(x:Bool)->Bool {{ return x; }}
"""
    return check(source, Provider.for_source(PROVIDER, interface() if data is None else data),
                 source_profile='readonly-bytes').observation['providers']['release']


class CoreInstances(unittest.TestCase):
    def test_projection_preserves_source_and_physical_facts(self):
        data = interface(); before = deepcopy(data)
        instance = bind(data)
        self.assertEqual(data, before)
        self.assertEqual(instance['callee'], 'finish<word>')
        self.assertEqual(instance['formals'][0]['ty'], {'kind': 'buffer', 'element': {'kind': 'word'}})
        self.assertEqual(instance['formals'][0]['entry'], True)
        self.assertEqual(instance['formals'][0]['err'], False)

    def test_opaque_generic_representation_is_closed(self):
        data = interface()
        data['nominals'] = [dict(name='Queue', params=['X'], hostOwned=False,
                                constructible=False, anchor=None, resource=True, fields=[])]
        data['procedures'][0]['formals'][0]['ty'] = dict(kind='nominal', name='Queue', arguments=[PARAM])
        self.assertEqual(bind(data)['formals'][0]['ty'],
                         {'kind': 'nominal', 'name': 'Queue', 'arguments': [{'kind': 'word'}]})
        for field, value in [('hostOwned', True), ('constructible', True),
                             ('anchor', {'kind': 'word'}), ('pairedRoots', []), ('params', [])]:
            bad = deepcopy(data); bad['nominals'][0][field] = value
            with self.subTest(field=field), self.assertRaises((Diagnostic, RuntimeError)):
                bind(bad)

    def test_target_and_type_argument_refusals(self):
        for name, args in [('absent', ('word',)), ('surface_export', ()),
                           ('finish', ()), ('finish', ('word', 'word')),
                           ('finish', ('Item',)), ('finish<word>', ('word',))]:
            with self.subTest(name=name, args=args), self.assertRaises((Diagnostic, RuntimeError)):
                bind(name=name, arguments=args)
        # Order-constrained families still require a separate binding. A key
        # bound over a word actual is discharged at selection since
        # fc7e54717: word trivially satisfies the key bound, so the
        # key-parameterized procedure binds as an ordinary word library.
        data = interface(); data['procedures'][0]['orderParams'] = ['T']
        with self.subTest(field='orderParams'), self.assertRaises((Diagnostic, RuntimeError)):
            bind(data)
        data = interface(); data['procedures'][0]['keyParams'] = ['T']
        instance = bind(data)
        self.assertEqual(instance['callee'], 'finish<word>')
        self.assertEqual(instance['formals'][0]['ty'], {'kind': 'buffer', 'element': {'kind': 'word'}})

    def test_nonterminal_or_borrowed_owner_refuses(self):
        for field, value in [('ok', True), ('err', True), ('entry', False),
                             ('loanFrom', 'root'), ('loanFromAny', []), ('pairedFrom', [])]:
            data = interface(); data['procedures'][0]['formals'][0][field] = value
            with self.subTest(field=field), self.assertRaises((Diagnostic, RuntimeError)):
                bind(data)
        data = interface()
        data['procedures'][0]['formals'].append(dict(name='extra',ty={'kind':'word'},
                                                   entry=True,ok=True,err=True,loanFrom=None))
        with self.assertRaises((Diagnostic, RuntimeError)): bind(data)

    def test_finite_family_constraint_cannot_be_erased_by_word_substitution(self):
        # The experimental Core float family is not a word-polymorphic helper.
        # Reject even a proposed word-containing family until its profile exists.
        for domain in ({'T': ['f32', 'f64']}, {'T': ['word', 'f64']},
                       {'T': []}, None, []):
            data = interface(); data['procedures'][0]['finiteDomains'] = domain
            before = deepcopy(data)
            with self.subTest(domain=domain), self.assertRaises((Diagnostic, RuntimeError)):
                bind(data)
            self.assertEqual(data, before)
        data = interface(); data['procedures'][0]['finiteDomains'] = {}
        self.assertEqual(bind(data)['callee'], 'finish<word>')

    def test_unresolved_or_nested_owner_representation_refuses(self):
        data = interface(); data['procedures'][0]['formals'][0]['ty']['element'] = dict(kind='parameter',name='Other')
        with self.assertRaises((Diagnostic, RuntimeError)): bind(data)
        data = interface(); data['procedures'][0]['formals'][0]['ty']['element'] = dict(kind='buffer',element=PARAM)
        with self.assertRaises((Diagnostic, RuntimeError)): bind(data)


if __name__ == '__main__':
    unittest.main()
