"""Declared result positions precede local discovery and preserve word custody."""
from copy import deepcopy
import json
from pathlib import Path
import unittest

from surface.compiler.core_calls import CoreLibrary
from surface.compiler.operation_trees import derive, emit_private

ROOT=Path(__file__).resolve().parents[2]


class OperationResultFrames(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.corpus=json.loads((ROOT/'surface/tests/operations/settlement/nested/source/result-frames.json').read_text())
        record=json.loads((ROOT/'docs/spec/results/surface-nested-operation-generation.json').read_text())
        interface=json.loads(next(c['stdout'] for c in record['commands'] if c['label']=='baseline-provider-query'))
        cls.library=CoreLibrary(ROOT/'core/bench/resource/owned-read/protocol.vive',interface)

    def plan(self,source=None,results=None):
        source=self.corpus['plan'] if source is None else source
        return derive(self.library,source['operation'],source['arms'],
                      result_words=self.corpus['result_words'] if results is None else results)

    def test_order_is_declared_before_local_initialization(self):
        plan=self.plan()
        self.assertEqual(plan.result_words,('reused','following'))
        for edge,names in self.corpus['expected_contract'].items():
            self.assertEqual(list(plan.boundary.roles(edge)),names)
        self.assertNotIn('observed',[f.name for f in plan.boundary.formals])
        emitted=emit_private(plan,'finish')
        # A vacant declaration is not an entry initializer. Real assignments
        # remain inside the branches that establish their values.
        self.assertNotIn('  set ',emitted.split('  call late_ack',1)[0])

    def test_permuted_membership_does_not_swap_declared_values(self):
        source=deepcopy(self.corpus['plan'])
        def reverse(actions):
            for action in actions:
                if 'call' in action:reverse(action['ok']);reverse(action['err'])
                if 'return' in action:action['roles'].reverse()
        for arm in source['arms'].values():reverse(arm)
        self.assertEqual(emit_private(self.plan(),'finish'),emit_private(self.plan(source),'finish'))

    def test_result_declarations_cannot_capture_roles_or_hide_unused_outputs(self):
        for results in (['reused','reused'],['slot','following'],['done','following'],
                        ['reused','following','unused'],'reused',[None]):
            with self.subTest(results=results),self.assertRaises(ValueError):self.plan(results=results)

    def test_word_moves_require_live_sources_and_vacant_declared_results(self):
        for action in ({'move':'absent','to':'following'}, {'move':'observed','to':'scratch'},
                       {'move':'observed','to':'reused'}):
            source=deepcopy(self.corpus['plan'])
            source['arms']['ok'][0]['ok'][0]['ok'][0]['ok'][1]=action
            with self.subTest(action=action),self.assertRaises(ValueError):self.plan(source)

    def test_opaque_moves_reuse_and_self_transfer_reject(self):
        for mutation in ('opaque','reuse','self'):
            source=deepcopy(self.corpus['plan'])
            observer=source['arms']['ok'][0]['ok'][0]
            if mutation=='opaque':observer['ok'].insert(0,{'move':'next','to':'following'})
            else:
                leaf=observer['ok'][0]['ok']
                leaf.insert(-1,{'move':'observed' if mutation=='reuse' else 'following','to':'following'})
            with self.subTest(mutation=mutation),self.assertRaises(ValueError):self.plan(source)

    def test_declared_results_count_toward_the_entire_frame_budget(self):
        with self.assertRaisesRegex(ValueError,'256 frame slots'):
            self.plan(results=['out'+str(i) for i in range(256)])


if __name__=='__main__':unittest.main()
