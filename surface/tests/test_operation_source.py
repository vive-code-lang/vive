"""Frozen nested-source refusals, metadata changes, and actual source origins."""
from copy import deepcopy
import json
from pathlib import Path
import unittest

from surface.compiler.core_calls import CoreLibrary
from surface.compiler.frontend import Diagnostic
from functools import partial
from surface.compiler.operation_source import parse, elaborate, probe

# Retain the explicitly selected, unadmitted positional research control.
parse = partial(parse, result_mode="positional-control")
probe = partial(probe, result_mode="positional-control")

ROOT=Path(__file__).resolve().parents[2]
HERE=ROOT/'surface/tests/operations/settlement/nested/source'


class OperationSource(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        report=json.loads((ROOT/'docs/spec/results/surface-nested-operation-generation.json').read_text())
        cls.interface=json.loads(next(c['stdout'] for c in report['commands'] if c['label']=='baseline-provider-query'))
        cls.cases=json.loads((HERE/'source-cases.json').read_text())
        cls.base=(HERE/'inferred.vive').read_text()
        cls.explicit=(HERE/'explicit.vive').read_text()
        cls.generation=(HERE/'generation.vive').read_text()

    def library(self,interface=None):
        return CoreLibrary(ROOT/'core/bench/resource/owned-read/protocol.vive',
                           deepcopy(self.interface) if interface is None else interface)

    def rejected(self,source,code,library=None):
        with self.assertRaises(Diagnostic) as caught:
            probe(source,self.library() if library is None else library,source_name='example.vive')
        self.assertEqual(caught.exception.code,code)
        self.assertEqual(caught.exception.token.source,'example.vive')
        return caught.exception

    def test_frozen_source_neighbors(self):
        self.assertEqual(len(self.cases['refusals']),30)
        for row in self.cases['refusals']:
            with self.subTest(id=row['id']):self.rejected(row['source'],row['code'])

    def test_explicit_and_inferred_bindings_emit_the_same_complete_program(self):
        lib=self.library()
        a=probe(self.base,lib); b=probe(self.explicit,lib)
        self.assertEqual(a.emit()[0],b.emit()[0])
        self.assertEqual(a.plan.boundary.roles('entry'),('slot','late','notice'))
        self.assertEqual(a.plan.boundary.roles('ok'),('slot','result_0'))
        self.assertEqual(a.plan.boundary.roles('err'),('slot','late'))
        self.assertEqual(a.identity_edges,('err',))

    def test_generation_words_follow_source_positions_not_provider_discovery(self):
        unit=probe(self.generation,self.library())
        self.assertEqual(unit.plan.boundary.roles('ok'),('slot','result_0','result_1'))
        self.assertEqual(unit.plan.result_words,('result_0','result_1'))
        text,_=unit.emit(); self.assertIn('  move ',text)
        self.assertNotIn('  set ',text.split('  call late_ack',1)[0])

    def test_public_module_loader_does_not_admit_the_experiment(self):
        from surface.compiler.modules import load
        for name in self.cases['accepted']:
            with self.subTest(name=name),self.assertRaises(Diagnostic):
                load(HERE/name,self.library())

    def test_nested_instruction_origins_are_actual_source_actions(self):
        unit=probe(self.generation,self.library(),source_name='generation.vive')
        core,rows=unit.emit(); lines=core.splitlines(); source=self.generation.splitlines()
        mapped={r['core_line']:r for r in rows}
        for index,line in enumerate(lines,1):
            if line.strip().startswith(('call ','set ','move ','return ')):
                row=mapped[index]; authored=source[row['line']-1][row['column']-1:]
                self.assertEqual(row['source'],'generation.vive')
                if line.strip().startswith('call '):
                    target=line.strip().split()[1]
                    self.assertTrue(authored.startswith('core.'+target), (line,authored))
                elif line.strip().startswith(('set ','move ')):
                    self.assertTrue(authored.startswith(('1,','0,','0);','value);')),(line,authored))
                else:self.assertTrue(authored.startswith(('return','core.late_ack')))
        labels=[line for line in lines if line.endswith(':')]
        self.assertEqual(len(labels),len(set(labels)))

    def test_parse_is_provider_independent_and_reelaboration_is_fresh(self):
        ast=parse(self.base)
        self.assertEqual(elaborate(ast,self.library()).emit()[0],probe(self.base,self.library()).emit()[0])
        interface=deepcopy(self.interface)
        proc=next(p for p in interface['procedures'] if p['name']=='close_ready')
        proc['formals'].append(dict(name='stamp',ty={'kind':'word'},entry=False,ok=True,err=True,loanFrom=None))
        with self.assertRaisesRegex(Diagnostic,'every live duty'):
            elaborate(ast,self.library(interface))
        repaired=self.base.replace('return (1);','drop(stamp); return (1);')
        unit=probe(repaired,self.library(interface));self.assertIn('  drop ',unit.emit()[0])

    def test_input_ambiguity_does_not_use_matching_names_as_a_tie_breaker(self):
        interface=deepcopy(self.interface)
        proc=next(p for p in interface['procedures'] if p['name']=='late_ack')
        extra=deepcopy(next(f for f in proc['formals'] if f['name']=='done'));extra['name']='other'
        proc['formals'].append(extra);lib=self.library(interface)
        error=self.rejected(self.base,'S_TREE_BIND',lib)
        self.assertEqual(error.token.text,'core.recycle')
        self.assertIn('exactly one',error.message)
        repaired=self.base.replace('core.recycle()','core.recycle(done:done)')
        repaired=repaired.replace('return (1);','return (1, other);').replace('return (0);','return (0, other);')
        unit=probe(repaired,lib)
        self.assertEqual(unit.plan.boundary.roles('ok'),('slot','result_0','other'))

    def test_changed_masks_and_renamed_inputs_need_deliberate_repairs(self):
        interface=deepcopy(self.interface)
        close=next(p for p in interface['procedures'] if p['name']=='close_ready')
        next(f for f in close['formals'] if f['name']=='ready')['err']=True
        error=self.rejected(self.base,'S_TREE_POLICY',self.library(interface))
        self.assertEqual(error.token.text,'both')
        next(f for f in close['formals'] if f['name']=='ready').update(name='ticket',err=False)
        self.assertEqual(probe(self.base,self.library(interface)).plan.boundary.roles('ok'),('slot','result_0'))
        self.rejected(self.explicit,'S_TREE_BIND',self.library(interface))

    def test_role_selection_is_independent_of_provider_order(self):
        interface=deepcopy(self.interface);interface['procedures'].reverse()
        for proc in interface['procedures']:proc['formals'].reverse()
        unit=probe(self.generation,self.library(interface))
        self.assertEqual(unit.plan.boundary.roles('ok'),('slot','result_0','result_1'))
        self.assertEqual(unit.plan.result_words,('result_0','result_1'))

    def test_result_names_cannot_capture_authored_provider_or_local_names(self):
        source=self.base.replace('return (1);','result_0 := 1; return (result_0);')
        unit=probe(source,self.library())
        self.assertEqual(unit.plan.result_words,('_result_0',))
        self.assertEqual(unit.plan.boundary.roles('ok'),('slot','_result_0'))

    def test_shared_continuation_expansion_has_a_real_budget(self):
        interface=deepcopy(self.interface)
        proc=deepcopy(next(p for p in interface['procedures'] if p['name']=='close_ready'))
        proc['name']='noop';proc['formals']=[f for f in proc['formals'] if f['name']=='slot']
        interface['procedures'].append(proc)
        inner='return (1);'
        for _ in range(12):inner='core.noop() both { '+inner+' }'
        error=self.rejected(self.base.replace('return (1);',inner),'S_LIMIT',self.library(interface))
        self.assertIn('expanded',error.message)
        inner='return (1);'
        for _ in range(34):inner='core.noop() both { '+inner+' }'
        self.rejected(self.base.replace('return (1);',inner),'S_LIMIT',self.library(interface))

    def test_ambient_duty_stays_live_across_the_unrelated_helper(self):
        record=json.loads((ROOT/'docs/spec/results/surface-operation-ambient-plan.json').read_text())
        interface=json.loads(next(c['stdout'] for c in record['commands'] if c['label']=='baseline-provider-query'))
        source=(HERE/'ambient.vive').read_text();lib=self.library(interface)
        unit=probe(source,lib)
        self.assertEqual(unit.plan.boundary.roles('ok'),('slot','result_0'))
        self.assertIn('  call fixture_measure_root ',unit.emit()[0])
        self.rejected(source.replace('drop(size);','drop(done);'),'S_TREE_BIND',lib)

    def test_wrong_refusal_policies_are_admitted_but_not_claimed_correct(self):
        for name,words in (('wrong-close-refusal.vive',1),('wrong-observer-refusal.vive',2)):
            with self.subTest(name=name):
                unit=probe((HERE/name).read_text(),self.library())
                self.assertEqual(len(unit.plan.result_words),words)
                self.assertEqual(unit.plan.boundary.roles('err'),('slot','late'))


if __name__=='__main__':unittest.main()
