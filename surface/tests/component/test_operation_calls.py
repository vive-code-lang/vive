"""Independent custody/dependency examples for admitted private operation forwardings."""
from copy import deepcopy
from pathlib import Path
import unittest

from surface.tests.native import Provider, request
from surface.tests.fixtures.operations import Unit

PROVIDER = Path(__file__).resolve().parents[3]/'core/bench/resource/owned-read/protocol.vive'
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


class OperationCalls(unittest.TestCase):
    def test_submission_and_split_forward_complete_custody_on_both_exits(self):
        cases = [
            ('submit', 'allow:1', ['slot','ready','data'], ['slot','op'], ['slot','ready','data']),
            ('target_first', 'value:0', ['slot','both','notice'], ['slot','data','late'], ['slot','both']),
        ]
        for target, bindings, entry, ok, err in cases:
            with self.subTest(target=target):
                unit=Unit(f'module m; finish=core.{target}({bindings});',Provider(PROVIDER,interface()))
                self.assertEqual(list(unit.roles('entry')),entry)
                self.assertEqual(list(unit.roles('ok')),ok)
                self.assertEqual(list(unit.roles('err')),err)
                concrete={f['name']:f for f in unit.contract()['roles']}
                for name in set(entry+ok+err)-{'slot','data'}:
                    self.assertEqual(concrete[name]['anchor'],'slot')
                core,rows=unit.emit()
                self.assertIn(f'  call {target} ',core)
                self.assertTrue(rows)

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
            with self.subTest(mutation=mutation), self.assertRaises(RuntimeError):
                request('authoring-operations',path='',providerInterface=data,entries=['target_first'])

    def test_projection_neither_mutates_facts_nor_infers_disposal(self):
        data = interface(); before = deepcopy(data)
        def project(facts):
            return Unit('module m; finish=core.target_first(value:0);', Provider(PROVIDER,facts)).contract()
        first=project(data)
        self.assertEqual(data,before)
        data['nominals'][1]['resource']=True
        self.assertEqual(project(data),first)
        self.assertNotIn('finalizer', first)
        with self.assertRaises(RuntimeError):
            request('authoring-operations',path='',providerInterface=before,entries=['fixture_ready'])


if __name__ == '__main__':
    unittest.main()
