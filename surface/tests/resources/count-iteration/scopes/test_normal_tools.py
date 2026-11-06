"""Pure corruption controls; no language actor may be launched."""
from copy import deepcopy
import importlib.util
import json
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('_draft_R2_normal_tools',HERE/'normal_tools.py')
m=importlib.util.module_from_spec(spec);sys.modules[spec.name]=m;spec.loader.exec_module(m)
CASE=HERE/'case.json' if (HERE/'case.json').is_file() else HERE/'normal-tools/case.json'


class Controls(unittest.TestCase):
    def setUp(self):
        blocked=patch('subprocess.Popen',side_effect=AssertionError('pure controls cannot launch actors'))
        blocked.start();self.addCleanup(blocked.stop)
        self.case=json.loads(CASE.read_text())
        self.compiler_modules={name for name in sys.modules if name.startswith('surface.compiler')}

    def context(self):
        c=self.case;literal=c['context_literal'];key='scan_before';functions={}
        for name in literal['functions'][key]:
            functions[name]=deepcopy(c['signatures'][name])
            functions[name]['body']=c['body_before'] if name=='scan' else 'Core binding'
            if name=='scan':functions[name]['calls']=literal['calls'][key]
        return dict(profile='scalar-0',module='r2_retained_worker',validation='surface-check-passed',entry='scan',
            revision=m.blob('literal source bytes'),boundaries=deepcopy(literal['boundaries']),
            public_admission=True,experimental=False,functions=functions,resources=deepcopy(literal['resources']),
            sums={},callers=['via_worker'],omitted_functions=2,
            domains={k:c['api_literal']['full_domains'][k] for k in literal['domain_keys'][key]})

    def test_finite_protocol_is_declared_before_launch(self):
        plan=m.stages(self.case)
        self.assertEqual(len(plan),90);self.assertEqual(len({row[0] for row in plan}),90)
        self.assertEqual(sum(code==2 for _,code in plan),26)
        self.assertIn(['unused-helper-authority-inspect',0],plan)
        self.assertIn(['compiled-stale-retarget',2],plan)
        self.assertEqual({name for name in sys.modules if name.startswith('surface.compiler')},self.compiler_modules)

    def test_API_checks_real_two_word_contract_and_exact_fingerprint(self):
        for selected in (False,True):
            value=m.api_literal(self.case,selected);m.check_api(value,self.case,selected)
            for mutation in ('fingerprint','result','domain'):
                bad=deepcopy(value)
                if mutation=='fingerprint':bad['fingerprint']='0'*64
                elif mutation=='result':bad['functions']['via_worker']['result']='Report'
                else:bad['domains']['Code']=[0,64]
                with self.assertRaises(ValueError):m.check_api(bad,self.case,selected)

    def test_context_rejects_wrong_revision_authority_body_and_closure(self):
        correct=self.context();m.check_context(correct,self.case,'literal source bytes','scan',False,'structured')
        for mutation in ('revision','authority','body','calls','closure','callers','domains'):
            bad=deepcopy(correct)
            if mutation=='revision':bad['revision']='0'*40
            elif mutation=='authority':bad['boundaries']['custody']='flow-sensitive owner facts'
            elif mutation=='body':bad['functions']['scan']['body']=self.case['body_good']
            elif mutation=='calls':bad['functions']['scan']['calls']=[]
            elif mutation=='closure':bad['functions'].pop('read_reader')
            elif mutation=='callers':bad['callers']=[]
            else:bad['domains'].pop('Small')
            with self.assertRaises(ValueError):m.check_context(bad,self.case,'literal source bytes','scan',False,'structured')
        bad=deepcopy(correct);bad['experimental']=True
        with self.assertRaises(ValueError):m.check_context(bad,self.case,'literal source bytes','scan',False,'structured')

    def test_full_source_does_not_hide_invalid_selection_or_changed_bytes(self):
        value=self.context();value.update(format='source',files={'source.vive':'literal source bytes'})
        m.check_context(value,self.case,'literal source bytes','scan',False,'source')
        value['files']['source.vive']='changed bytes'
        with self.assertRaises(ValueError):m.check_context(value,self.case,'literal source bytes','scan',False,'source')

    def test_stale_and_semantic_refusals_cannot_be_coerced(self):
        m.refusal(dict(status='rejected',code='E_STALE'),'E_STALE',True)
        m.refusal(dict(status='rejected',diagnostic=dict(code='S_RESOURCE')),'S_RESOURCE')
        for value in (dict(status='tool-error',code='E_STALE'),
                      dict(status='rejected',code='S_RESOURCE'),
                      dict(status='rejected',diagnostic=dict(code='E_STALE'))):
            with self.assertRaises((ValueError,KeyError)):m.refusal(value,'E_STALE',True)


if __name__=='__main__':unittest.main()
