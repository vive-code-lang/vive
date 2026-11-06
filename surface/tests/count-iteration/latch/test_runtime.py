"""Pure planning/codec sensitivity; never launch compiler, C or language targets."""
from copy import deepcopy
import importlib.util
from pathlib import Path
from types import SimpleNamespace
import sys
import unittest

sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('_private_latch_runtime',HERE/'runtime.py')
m=importlib.util.module_from_spec(spec); sys.modules[spec.name]=m; spec.loader.exec_module(m)
retirement=m.load(m.ROOT/m.POSITIVE,'_latch_actual_retirement_for_pure_checks')
rt=retirement.rt
abi=m.load(m.ROOT/m.ABI,'_latch_actual_ABI_for_pure_checks')


class Controls(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cases=rt.decode((m.ROOT/m.FIXTURES/'cases.json').read_text())
        cls.rows={x['id']:x for x in [*cls.cases['cases'],*cls.cases['writeback_cases']]}

    def test_exact_bounded_entry_group_plan(self):
        groups=m.group_rows(self.cases)
        out=m.ROOT/'.local/object-model-research/never-created-latch-plan'
        units=[dict(g,id=style+'-'+('writeback-' if g['writeback'] else '')+g['entry'],style=style,
            directory=out/'units'/(style+'-'+('writeback-' if g['writeback'] else '')+g['entry']))
            for style in ('inline','shared') for g in groups]
        r=SimpleNamespace(out=out,input_dir=out/'inputs',groups=groups,units=units,
            tools=dict(python='/not-launched/python',lake='/not-launched/lake',cc='/not-launched/cc'),
            rejections=rt.decode((m.ROOT/m.FIXTURES/'rejections.json').read_text())['cases'])
        plan=m.plan(r)
        self.assertEqual(len(plan),432)
        for kind,count in [('api',16),('refusal',4),('emit',32),('Reference',32),
                           ('export',32),('build',96),('native',150)]:
            self.assertEqual(sum(x['kind']==kind for x in plan),count)
        self.assertEqual(sum(len(g['rows']) for g in groups),25)
        self.assertFalse(out.exists())

    def test_actual_scalar_ABI_helper_rejects_masks_and_C_type_drift(self):
        for style in ('inline','shared'):
            row=self.rows['plain-3']
            formal=dict(ty=dict(kind='word'),entry=True,ok=True,err=True)
            if style=='inline': formal['valueInput']=True
            interface=dict(procedures=[dict(name='surface_export',params=[],keyParams=[],orderParams=[],
                formals=[formal,dict(ty=dict(kind='word'),entry=False,ok=True,err=False)])])
            item=dict(style=style,rows=[row],outputs=1)
            abi.check_abi(interface,item)
            bad=deepcopy(interface); bad['procedures'][0]['formals'][1]['err']=True
            with self.assertRaises(ValueError): abi.check_abi(bad,item)
        rt.check_c_abi('bool vive_loop(uint64_t n, uint64_t *out) { return true; }',item)
        with self.assertRaises(ValueError):
            rt.check_c_abi('bool vive_loop(uint32_t n, uint64_t *out) { return true; }',item)

    def test_independent_API_drift_is_rejected(self):
        for entry,writeback in [('plain',False),('high',False),('zero',False),('run',True)]:
            expected=m.api_literal(entry,writeback)
            m.check_api(expected,entry,writeback,rt.same)
            bad=deepcopy(expected); bad['functions'][entry]['parameters'][0][1]='Total'
            with self.assertRaises(ValueError): m.check_api(bad,entry,writeback,rt.same)

    def test_false_unchanged_sentinel_and_success_zero_are_distinct(self):
        trap=self.rows['copy_guard-3']; zero=self.rows['plain-0']
        expected=m.native_literal(trap)
        m.check_native(expected,trap,rt.same)
        self.assertEqual(expected['outputs_after'],[91])
        bad=deepcopy(expected); bad['outputs_after']=[0]
        with self.assertRaises(ValueError): m.check_native(bad,trap,rt.same)
        with self.assertRaises(ValueError): m.check_native(m.native_literal(zero),trap,rt.same)

    def test_true_Reference_Fault_cannot_be_coerced_to_ordinary_false(self):
        row=self.rows['copy_guard-3']
        correct=dict(inputs=row['inputs'],**row['expected'])
        m.check_reference([correct],[row],rt.same)
        fault=deepcopy(correct); fault['fault']='explicit fault diagnostic'
        with self.assertRaises(ValueError): m.check_reference([fault],[row],rt.same)

    def test_reviewed_retirement_is_reused_without_legacy_constructor(self):
        C=m.receiver_class(retirement)
        self.assertIs(C.retire,retirement.Qualifier.retire)
        self.assertIs(C.binary_identity,retirement.Qualifier.binary_identity)
        self.assertIsNot(C.__init__,retirement.Qualifier.__init__)
        self.assertNotEqual(m.CORE_BUILD,'a603557438004418a81ffba1eeaae8262180434d')


if __name__=='__main__': unittest.main()
