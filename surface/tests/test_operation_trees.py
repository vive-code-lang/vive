"""Frozen nested-plan boundaries and adversarial checked-metadata changes."""
from copy import deepcopy
import json
from pathlib import Path
import unittest

from surface.compiler.core_calls import CoreLibrary
from surface.compiler.operation_calls import Slot, project
from surface.compiler.operation_trees import derive, emit_private

ROOT = Path(__file__).resolve().parents[2]
HERE = ROOT/'surface/tests/operations/settlement/nested'


class OperationTrees(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.corpus = json.loads((HERE/'cases.json').read_text())
        record = json.loads((ROOT/'docs/spec/results/surface-operation-split-planned.json').read_text())
        cls.interface = json.loads(next(c['stdout'] for c in record['commands'] if c['label'] == 'provider-query'))
        # Synthetic checked-interface neighbor, matching the separately executed
        # test-only observer. Runtime qualification queries its actual source.
        observer = deepcopy(next(p for p in cls.interface['procedures'] if p['name'] == 'close_ready'))
        observer['name'] = 'fixture_read_generation'
        observer['formals'][1].update(ok=True, err=True)
        observer['formals'].append(dict(name='value', ty={'kind':'word'}, entry=False,
                                       ok=True, err=True, loanFrom=None))
        cls.interface['procedures'].append(observer)

    def library(self, interface=None):
        return CoreLibrary(ROOT/'core/bench/resource/owned-read/protocol.vive',
                           self.interface if interface is None else interface)

    def plan(self, case='baseline', interface=None, source=None):
        value = self.corpus[case] if source is None else source
        return derive(self.library(interface), value['operation'], value['arms'])

    def test_both_frozen_complete_contracts(self):
        expected = self.corpus['expected']
        for case in ('baseline', 'generation'):
            with self.subTest(case=case):
                plan = self.plan(case)
                for edge in ('entry', 'ok', 'err'):
                    key = 'generation_ok' if case == 'generation' and edge == 'ok' else edge
                    self.assertEqual(list(plan.boundary.roles(edge)), expected[key])
                slots = {s.name:s for s in plan.slots}
                for name, kind in expected['types'].items():
                    if name in slots:
                        self.assertEqual(slots[name].core_type, kind)
                        if kind != 'word': self.assertIs(slots[name].anchor, slots['slot'])

    def test_frozen_malformed_neighbors(self):
        self.assertEqual(len(self.corpus['negative']), 28)
        for case in self.corpus['negative']:
            source = deepcopy(self.corpus['baseline'])
            path = case.get('remove', case.get('replace'))
            target = source
            for step in path[:-1]: target = target[step]
            if 'remove' in case: del target[path[-1]]
            else: target[path[-1]] = deepcopy(case['with'])
            with self.subTest(case=case['id']), self.assertRaises(ValueError):
                self.plan(source=source)

    def test_new_callee_duty_cannot_disappear(self):
        interface = deepcopy(self.interface)
        recycle = next(p for p in interface['procedures'] if p['name'] == 'recycle')
        duty = deepcopy(recycle['formals'][1])
        duty.update(name='leftover', entry=False, ok=True, err=True)
        recycle['formals'].append(duty)
        source = deepcopy(self.corpus['baseline'])
        with self.assertRaisesRegex(ValueError, 'every checked callee formal'):
            self.plan(source=source, interface=interface)
        source['arms']['ok'][1]['actuals']['leftover'] = 'leftover'
        with self.assertRaisesRegex(ValueError, 'every live duty'):
            self.plan(source=source, interface=interface)

    def test_unrelated_incoming_word_remains_an_obligation(self):
        interface = deepcopy(self.interface)
        initial = next(p for p in interface['procedures'] if p['name'] == 'late_ack')
        initial['formals'].append(dict(name='ambient',ty={'kind':'word'},entry=True,
                                      ok=True,err=True,loanFrom=None))
        with self.assertRaisesRegex(ValueError, 'every live duty'):
            self.plan(interface=interface)

    def test_output_cannot_overwrite_a_live_word_of_the_same_type(self):
        source = deepcopy(self.corpus['generation'])
        source['arms']['ok'][1]['ok'][0]['actuals']['value'] = 'reused'
        with self.assertRaisesRegex(ValueError, 'entry occupancy'):
            self.plan(source=source)

    def test_declared_callee_refusal_masks_are_not_success_masks(self):
        # These misuse cases precede the forced-refusal runtime receiver.
        source = deepcopy(self.corpus['baseline'])
        close = source['arms']['ok'][1]['ok'][0]
        close['err'][-1]['roles'].append('next')
        with self.assertRaisesRegex(ValueError, 'every live duty'):
            self.plan(source=source)
        source = deepcopy(self.corpus['baseline'])
        source['arms']['ok'][1]['err'] = deepcopy(source['arms']['ok'][1]['ok'])
        with self.assertRaisesRegex(ValueError, 'entry occupancy'):
            self.plan(source=source)

    def test_equal_looking_views_remain_distinct(self):
        op = project(self.library(), 'close_ready')
        a, b = Slot('slot','slice<word>'), Slot('slot','slice<word>')
        ready = Slot('next','Ready',a)
        with self.assertRaisesRegex(ValueError, 'different exact view'):
            op.bind({'slot':b,'ready':ready})

    def test_return_list_permutations_preserve_positional_words(self):
        source = deepcopy(self.corpus['generation'])
        source['arms']['ok'][1]['err'][-1]['roles'].reverse()
        self.assertEqual(emit_private(self.plan('generation'), 'finish'),
                         emit_private(self.plan(source=source), 'finish'))

    def test_limits_fail_before_unbounded_planning(self):
        source = deepcopy(self.corpus['baseline'])
        source['arms']['ok'][:0] = [{'set':'scratch','value':0}]*257
        with self.assertRaisesRegex(ValueError, '256 actions'):
            self.plan(source=source)
        interface = deepcopy(self.interface)
        inspect = deepcopy(next(p for p in interface['procedures'] if p['name'] == 'close_ready'))
        inspect.update(name='inspect', formals=[inspect['formals'][0]])
        interface['procedures'].append(inspect)
        source = deepcopy(self.corpus['baseline'])
        arm = source['arms']['ok']
        for _ in range(34):
            arm = [{'call':'inspect','actuals':{'slot':'slot'},'ok':arm,
                    'err':[{'return':'ok','roles':['done']}]}]
        source['arms']['ok'] = arm
        with self.assertRaisesRegex(ValueError, 'depth must not exceed 32'):
            self.plan(source=source, interface=interface)
        initial = next(p for p in interface['procedures'] if p['name'] == 'late_ack')
        initial['formals'] += [dict(name='extra'+str(i),ty={'kind':'word'},entry=False,
                                   ok=False,err=False,loanFrom=None) for i in range(257)]
        with self.assertRaisesRegex(ValueError, '256 frame slots'):
            self.plan(interface=interface)

    def test_generated_entry_cannot_capture_a_provider(self):
        plan = self.plan()
        for name in ('export', 'x\nend', '', None):
            with self.subTest(name=name), self.assertRaises(ValueError): emit_private(plan, name)
        interface = deepcopy(self.interface)
        next(p for p in interface['procedures'] if p['name']=='late_ack')['name']='surface_finish'
        source = deepcopy(self.corpus['baseline']); source['operation']='surface_finish'
        with self.assertRaisesRegex(ValueError, 'collides'):
            emit_private(self.plan(interface=interface, source=source), 'finish')


if __name__ == '__main__': unittest.main()
