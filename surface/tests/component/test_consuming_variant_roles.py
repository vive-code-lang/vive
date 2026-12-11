"""Manual checked-frame neighbors; actual Core admission is a separate gate."""
from pathlib import Path
import unittest

from surface.tests.native import Diagnostic, Provider, check

PROVIDER = Path(__file__).parents[1] / 'resources/buffered-writer/provider.vive'
WORD = {'kind': 'word'}


def nominal(name):
    return dict(kind='nominal', name=name, arguments=[])


def formal(name, ty, bits):
    return dict(name=name, ty=ty, loanFrom=None,
                **dict(zip(('entry', 'ok', 'err'), bits)))


def interface():
    # Physical order differs from authored order. Core owns arm order as well.
    declarations = [dict(name=n, params=[], fields=[], resource=True, hostOwned=False, constructible=False)
                    for n in ('Clean', 'Dirty', 'Uncertain')]
    arms = [dict(name='NoReceipt', payload=[nominal('Uncertain'), WORD]),
            dict(name='Cleaned', payload=[nominal('Clean')]),
            dict(name='DirtyLeft', payload=[nominal('Dirty'), WORD])]
    declarations.append(dict(name='WriteState', params=[], fields=[], resource=False, hostOwned=False,
                             constructible=False, alternatives=arms))
    procedures = [dict(name='flush_outcome',
        params=[], keyParams=[], orderParams=[], formals=[
            formal('right', WORD, (True, True, True)),
            formal('resource', nominal('Dirty'), (True, False, False)),
            formal('out', nominal('WriteState'), (False, True, False)),
            formal('left', WORD, (True, True, True))])]
    for owner in ('Clean', 'Dirty', 'Uncertain'):
        procedures.append(dict(name=f'drop_{owner.lower()}', params=[], keyParams=[], orderParams=[],
                               formals=[formal('owner', nominal(owner), (True, False, False))]))
    return dict(nominals=declarations, procedures=procedures)


OUTCOME = 'Cleaned(Clean), DirtyLeft(Dirty,Code), NoReceipt(Uncertain,Code)'


def bind(data, owners=(('ticket', 'Dirty', 'take'),), params=('left', 'ticket', 'right'),
         outcome=OUTCOME):
    modes = {name: (mode, resource) for name, resource, mode in owners}
    formals = []
    for name in params:
        mode, ty = modes.get(name, (None, 'Code'))
        formals.append(f'{mode + " " if mode else ""}{name}:{ty}')
    source = f"""module variant_roles;
domain Code = 0..63;
domain DoneCode = 0..0;
resource Clean using drop_clean;
resource Dirty using drop_dirty;
resource Uncertain using drop_uncertain;
drop_clean(take owner:Clean)->Result[DoneCode,DoneCode];
drop_dirty(take owner:Dirty)->Result[DoneCode,DoneCode];
drop_uncertain(take owner:Uncertain)->Result[DoneCode,DoneCode];
sum State {{ {outcome} }}
flush_outcome({', '.join(formals)}) -> State;
pub run() -> Bool {{ return true; }}
"""
    program = check(source, Provider(PROVIDER, data))
    return program.observation['providers']['flush_outcome']


class ConsumingVariantRoles(unittest.TestCase):
    def test_exact_owner_alias_and_physical_order(self):
        plan = bind(interface())
        formals = plan['formals']
        self.assertEqual([f['name'] for f in formals], ['right', 'resource', 'out', 'left'])
        self.assertEqual([formals[i]['name'] for i in plan['inputs']], ['left', 'resource', 'right'])
        self.assertEqual([f['name'] for f in formals if f['entry'] and not (f['ok'] or f['err'])],
                         ['resource'])
        self.assertEqual([f['name'] for f in formals if f['err']], ['right', 'left'])
        self.assertEqual([f['name'] for f in formals if f['ok']], ['right', 'out', 'left'])
        stored = plan['stored']
        self.assertEqual(formals[stored['slot']]['name'], 'out')
        self.assertFalse(stored['copyable'])
        self.assertEqual([(arm['name'], arm['types']) for arm in stored['arms']],
                         [('Cleaned', ['Clean']), ('DirtyLeft', ['Dirty', 'word']),
                          ('NoReceipt', ['Uncertain', 'word'])])

    def test_same_carrier_is_disambiguated_by_name_in_either_order(self):
        data = interface()
        fs = data['procedures'][0]['formals']
        fs[1]['name'] = 'first'
        fs.append(formal('second', nominal('Dirty'), (True, False, False)))

        def both(a, b):
            return bind(data, owners=((a, 'Dirty', 'take'), (b, 'Dirty', 'take')),
                        params=('left', a, b, 'right'))

        with self.assertRaisesRegex(Diagnostic, "'first', 'second'"):
            both('ticket', 'another')
        self.assertEqual(both('second', 'first')['inputs'], [3, 4, 1, 0])

    def test_legacy_scalar_path_does_not_admit_owner(self):
        data = interface()
        data['procedures'][0]['formals'][1]['name'] = 'ticket'
        with self.assertRaisesRegex(Diagnostic, 'requires Dirty|retained word'):
            bind(data, owners=())

    def test_owner_retained_on_either_exit_refuses(self):
        for edge in ('ok', 'err'):
            data = interface(); data['procedures'][0]['formals'][1][edge] = True
            with self.subTest(edge=edge), self.assertRaises(Diagnostic):
                bind(data)

    def test_explicit_exact_take_and_single_owner_required(self):
        for owners in ((('ticket', 'Clean', 'take'),), (('ticket', 'Dirty', 'edit'),),
                       (('ticket', 'Dirty', None),),
                       (('ticket', 'Dirty', 'take'), ('left', 'Dirty', 'take'))):
            with self.subTest(owners=owners), self.assertRaises(Diagnostic):
                bind(interface(), owners=owners)

    def test_host_constructible_scoped_and_generic_owners_refuse(self):
        for key, value in (('hostOwned', True), ('constructible', True),
                           ('params', ['T']), ('anchor', WORD), ('pairedRoots', [WORD])):
            data = interface(); data['nominals'][1][key] = value
            with self.subTest(key=key), self.assertRaises(Diagnostic):
                bind(data)

    def test_stored_arm_compares_instantiated_carriers(self):
        data = interface()
        variant = data['nominals'][-1]
        variant['params'] = ['T']
        variant['alternatives'][0]['payload'][0] = dict(kind='parameter', name='T')
        output = data['procedures'][0]['formals'][2]['ty']
        output['arguments'] = [nominal('Dirty')]
        with self.assertRaisesRegex(Diagnostic, 'NoReceipt.*WriteState<Dirty>.*Dirty,word.*Uncertain,word'):
            bind(data)
        output['arguments'] = [nominal('Uncertain')]
        self.assertEqual(bind(data)['stored']['arms'][-1]['types'], ['Uncertain', 'word'])

    def test_unmatched_constructor_identifies_both_names(self):
        with self.assertRaisesRegex(Diagnostic, 'DirtyDone.*DirtyLeft'):
            bind(interface(), outcome=OUTCOME.replace('DirtyLeft', 'DirtyDone'))

    def test_consuming_provider_can_return_a_scalar_variant(self):
        data = interface()
        data['nominals'][-1]['alternatives'] = [dict(name='Done', payload=[WORD])]
        bind(data, outcome='Done(Code)')

    def test_result_must_be_success_only(self):
        for key, value in (('ok', False), ('err', True)):
            data = interface(); data['procedures'][0]['formals'][2][key] = value
            with self.subTest(key=key), self.assertRaises(Diagnostic):
                bind(data)

    def test_snapshot_words_still_retained(self):
        for key in ('ok', 'err'):
            data = interface(); data['procedures'][0]['formals'][0][key] = False
            with self.subTest(key=key), self.assertRaisesRegex(Diagnostic, 'inputs must be retained'):
                bind(data)

    def test_dependency_metadata_cannot_hide_in_a_formal(self):
        for index in range(4):
            for key, value in (('loanFrom', 'left'), ('loanFromAny', ['left', 'right']),
                               ('pairedFrom', ['left', 'right'])):
                data = interface(); data['procedures'][0]['formals'][index][key] = value
                with self.subTest(index=index, key=key), self.assertRaises(Diagnostic):
                    bind(data)

    def test_duplicate_missing_and_misnamed_inputs_refuse(self):
        for params in (('left', 'ticket'), ('left', 'ticket', 'ticket', 'right'),
                       ('right', 'ticket', 'resource'), ('left', 'ticket', 'other')):
            with self.subTest(params=params), self.assertRaises(Diagnostic):
                bind(interface(), params=params)

    def test_nonboolean_roles_and_generic_constraints_refuse(self):
        neighbors = []
        for key in ('params', 'keyParams', 'orderParams'):
            data = interface(); data['procedures'][0][key] = ['T']; neighbors.append(data)
        data = interface(); data['procedures'][0]['finiteDomains'] = {'word': [0, 1]}; neighbors.append(data)
        data = interface(); data['procedures'][0]['formals'][1]['err'] = 0; neighbors.append(data)
        for data in neighbors:
            with self.subTest(procedure=data['procedures'][0]), self.assertRaises(Diagnostic):
                bind(data)


if __name__ == '__main__':
    unittest.main()
