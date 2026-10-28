"""Independent custody/dependency examples for the future operation connector."""
from copy import deepcopy
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from compiler.core_calls import CoreLibrary
from compiler.operation_calls import Slot, project

PROVIDER = Path(__file__).resolve().parents[2]/'core/bench/resource/owned-read/protocol.vive'
WORD = {'kind': 'word'}
VIEW = {'kind': 'slice', 'element': WORD}
BUFFER = {'kind': 'buffer', 'element': WORD}


def nominal(name, *args):
    return dict(kind='nominal', name=name, arguments=[nominal(a) for a in args])


def formal(name, ty, bits, anchor=None):
    return dict(name=name, ty=ty, loanFrom=anchor,
                **dict(zip(('entry', 'ok', 'err'), (bool(int(c)) for c in bits))))


def interface():
    # Authored from the reviewed custody contract, not the projection's output.
    return dict(nominals=[dict(name=name, params=params, anchor=VIEW, anchorView=VIEW,
        constructible=False, fields=[], hostOwned=False, resource=False) for name, params in
        [('Ready', []), ('Read', ['P']), ('LateAck', []), ('Settled', []), ('Receipt', ['K'])]],
        procedures=[dict(name='submit', params=[], keyParams=[], orderParams=[], formals=[
            formal('slot', VIEW, '111'), formal('ready', nominal('Ready'), '101', 'slot'),
            formal('data', BUFFER, '101'), formal('allow', WORD, '111'),
            formal('op', nominal('Read', 'Submitted'), '010', 'slot')]),
        dict(name='target_first', params=[], keyParams=[], orderParams=[], formals=[
            formal('slot', VIEW, '111'), formal('both', nominal('Read', 'Both'), '101', 'slot'),
            formal('notice', nominal('Receipt', 'Target'), '100', 'slot'),
            formal('value', WORD, '111'), formal('data', BUFFER, '010'),
            formal('late', nominal('LateAck'), '010', 'slot')])])


def plan(name='target_first', data=None):
    return project(CoreLibrary(PROVIDER, data if data is not None else interface()), name)


def actuals():
    root = Slot('home', 'slice<word>')
    return dict(slot=root, both=Slot('pending', 'Read<Both>', root),
        notice=Slot('event', 'Receipt<Target>', root), value=Slot('answer', 'word'),
        data=Slot('backing', 'buffer<word>'), late=Slot('late', 'LateAck', root))


class OperationCalls(unittest.TestCase):
    def test_submission_refusal_returns_both_original_roles(self):
        p = plan('submit')
        self.assertEqual(p.roles('entry'), ('slot', 'ready', 'data', 'allow'))
        self.assertEqual(p.roles('ok'), ('slot', 'allow', 'op'))
        self.assertEqual(p.roles('err'), ('slot', 'ready', 'data', 'allow'))

    def test_split_success_and_refusal_preserve_complete_custody(self):
        p, a = plan(), actuals()
        old = frozenset(a[k] for k in ('slot', 'both', 'notice', 'value'))
        unrelated = Slot('another-owner', 'Other')
        bound = p.bind(a)
        self.assertEqual(bound.advance(old | {unrelated}, 'ok'),
            frozenset(a[k] for k in ('slot', 'value', 'data', 'late')) | {unrelated})
        self.assertEqual(bound.advance(old | {unrelated}, 'err'),
            frozenset(a[k] for k in ('slot', 'both', 'value')) | {unrelated})
        # The disposable receipt is consumed on both paths, independently of duty.
        self.assertNotIn(a['notice'], bound.advance(old, 'err'))
        with self.assertRaisesRegex(ValueError, 'entry occupancy'):
            bound.advance(bound.advance(old, 'ok'), 'ok')

    def test_equal_named_views_do_not_share_identity(self):
        p, a = plan(), actuals()
        sibling = Slot(a['slot'].name, a['slot'].core_type)
        self.assertIsNot(sibling, a['slot'])
        for role in ('both', 'notice', 'late'):
            bad = dict(a); bad[role] = Slot(a[role].name, a[role].core_type, sibling)
            with self.subTest(role=role), self.assertRaisesRegex(ValueError, 'different exact view'):
                p.bind(bad)

    def test_swapped_roles_wrong_phase_and_aliases_refuse(self):
        for mutation in ('swap', 'phase', 'receipt', 'alias', 'missing'):
            p, a = plan(), actuals()
            if mutation == 'swap': a['late'], a['data'] = a['data'], a['late']
            elif mutation == 'phase': a['both'] = Slot('pending', 'Read<Submitted>', a['slot'])
            elif mutation == 'receipt': a['notice'] = Slot('event', 'Receipt<Ack>', a['slot'])
            elif mutation == 'alias': a['late'] = a['both']
            else: a.pop('late')
            with self.subTest(mutation=mutation), self.assertRaises(ValueError): p.bind(a)

    def test_unavailable_input_and_occupied_output_refuse(self):
        p, a = plan(), actuals()
        old = frozenset(a[k] for k in ('slot', 'both', 'notice', 'value'))
        for live in (old - {a['slot']}, old - {a['both']}, old | {a['data']}, old | {a['late']}):
            with self.subTest(live=live), self.assertRaisesRegex(ValueError, 'entry occupancy'):
                p.bind(a).advance(live, 'ok')
        for event in ('fault', 'cancel', 'abandon', 'shutdown'):
            with self.subTest(event=event), self.assertRaises(ValueError): p.bind(a).advance(old, event)

    def test_incomplete_or_widened_metadata_refuses(self):
        for mutation in ('root-exit', 'root-origin', 'union', 'pair', 'scoped-field',
                         'constructible', 'host', 'anchor-type', 'arity', 'generic', 'finite'):
            data = interface(); proc = data['procedures'][1]; n = data['nominals'][1]
            if mutation == 'root-exit': proc['formals'][0]['err'] = False
            elif mutation == 'root-origin': proc['formals'][1]['loanFrom'] = 'missing'
            elif mutation == 'union': proc['formals'][1]['loanFromAny'] = ['slot']
            elif mutation == 'pair': n['pairedRoots'] = []
            elif mutation == 'scoped-field': n['anchorField'] = 'child'
            elif mutation == 'constructible': n['constructible'] = True
            elif mutation == 'host': n['hostOwned'] = True
            elif mutation == 'anchor-type': n['anchorView'] = WORD
            elif mutation == 'arity': n['params'] = []
            elif mutation == 'generic': proc['params'] = ['T']
            else: proc['finiteDomains'] = {'T': ['f32', 'f64']}
            with self.subTest(mutation=mutation), self.assertRaises(ValueError): plan(data=data)

    def test_projection_neither_mutates_facts_nor_infers_disposal(self):
        data = interface(); before = deepcopy(data)
        p = plan(data=data)
        self.assertEqual(data, before)
        data['nominals'][1]['resource'] = True
        self.assertEqual(plan(data=data), p)
        self.assertFalse(hasattr(p, 'finalizer'))
        with self.assertRaises(ValueError): project(CoreLibrary(PROVIDER, before), 'fixture_ready')


if __name__ == '__main__':
    unittest.main()
