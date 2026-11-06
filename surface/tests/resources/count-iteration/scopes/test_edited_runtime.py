"""Pure edited-client controls; no target actor may be launched."""
from collections import Counter
from copy import deepcopy
import importlib.util
import json
from pathlib import Path
import sys
from types import SimpleNamespace
import unittest
from unittest.mock import patch

sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('_private_edited_runtime',HERE/'edited_runtime.py')
m=importlib.util.module_from_spec(spec);sys.modules[spec.name]=m;spec.loader.exec_module(m)
codec=m.load(m.ROOT/m.CODEC,'_edited_pure_codec')
CASE=m.ROOT/m.CASE
if not CASE.is_file():CASE=m.ROOT/'.local/object-model-research/owner-count-r2-tools-draft/case.json'


class Controls(unittest.TestCase):
    def setUp(self):
        blocked=patch('subprocess.Popen',side_effect=AssertionError('pure controls cannot launch an actor'))
        blocked.start();self.addCleanup(blocked.stop)
        self.case=json.loads(CASE.read_text())

    def test_exact_original_plus_one_Ok7_edit(self):
        template=(m.ROOT/self.case['source_path']).read_text()
        expected=template.replace('@POLICY@','keep').replace(self.case['body_before'],'{ return Ok(7); }',1)
        self.assertEqual(m.edited_source(template,self.case),expected)
        bad=deepcopy(self.case);bad['body_good']='{ return Ok(8); }'
        with self.assertRaises(ValueError):m.edited_source(template,bad)
        with self.assertRaises(ValueError):m.edited_source(template+template,self.case)

    def test_one_informed_literal_preserves_real_raw_places_and_owner(self):
        row=m.informed_row(self.case,codec);raw=codec.native_literal(row,'keep')
        self.assertEqual(codec.check_native(raw,row,'keep')['words'],[0,7])
        for key,value in [('words',[0,7]),('outputs_after',[0,7,93]),('finalizations',2),('live',1)]:
            bad=deepcopy(raw);bad[key]=value
            with self.assertRaises(ValueError):codec.check_native(bad,row,'keep')
        bad=deepcopy(raw);bad['physical']['logical_native_token']=2
        with self.assertRaises(ValueError):codec.check_native(bad,row,'keep')

    def test_live_or_failed_primary_is_not_a_prerequisite(self):
        data=dict(format='count-scope-primary-runtime-1',status='passed-primary39-count-scope-Source-Reference-native',
            source_revision=m.PRIMARY,actual_core_tools_built_from='CORE',first_failure=None,failures=[],remaining_outputs=[])
        m.primary_header(data,'CORE')
        for key,value in [('status','running'),('source_revision','0'*40),('first_failure',{}),('remaining_outputs',['binary'])]:
            bad=deepcopy(data);bad[key]=value
            with self.assertRaises(ValueError):m.primary_header(bad,'CORE')
        with self.assertRaises(ValueError):m.recount_tools(dict(status='running'),self.case,None,'unused')

    def test_exact_44_actor_slice_and_public_auditor(self):
        out=HERE/'never-created-plan';row=m.informed_row(self.case,codec)
        r=SimpleNamespace(out=out,row=row,source=out/'source.vive',provider=out/'provider.vive',
            script=out/'scripted/provider.vive',transport=out/'transport/result.c',observer=out/'observer.c',
            tools=dict(python='/never/python',lake='/never/lake',cc='/never/cc'),
            args=SimpleNamespace(primary_auditor=m.ROOT/m.AUDIT,primary_report=out/'old-report.json',primary_artifacts=out/'old'))
        r.units=[dict(id=s,style=s,directory=out/s,core=out/s/'generated.vive',reference=out/'reference'/s/'client.vive')
                 for s in ('inline','shared')]
        latch=SimpleNamespace(REFERENCE='surface/tests/results/Reference.lean',MODES={
            'O0':['-O0'],'O2':['-O2'],'sanitized':['-O1','-fsanitize=address,undefined','-fno-sanitize-recover=all']})
        plan=m.plan(r,latch,codec)
        self.assertEqual(Counter(s['kind'] for s in plan),dict(audit=1,version=2,admit=7,snapshot=7,
            **{'Source-check':1,'api':2,'emit':2,'Reference':2,'grant-denial':6,'export':2,'build':6,'native':6}))
        self.assertEqual(len(plan),44);self.assertEqual(plan[0]['argv'][1],str(m.ROOT/m.AUDIT))
        self.assertFalse(out.exists())


if __name__=='__main__':unittest.main()
