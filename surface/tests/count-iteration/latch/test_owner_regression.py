"""Pure draft controls; Git reads only, no compiler or native process launches."""
from collections import Counter
from copy import deepcopy
import importlib.util
from pathlib import Path
import posixpath
import subprocess
import sys
from types import SimpleNamespace
import unittest
from unittest.mock import patch

sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent
SCRIPT=HERE/'owner_regression.py' if (HERE/'owner_regression.py').is_file() else HERE/'runtime.py'
spec=importlib.util.spec_from_file_location('_owner_regression_draft',SCRIPT)
m=importlib.util.module_from_spec(spec);sys.modules[spec.name]=m;spec.loader.exec_module(m)
latch=m.load(m.ROOT/m.LATCH,'_owner_pure_latch')
positive=m.load(m.ROOT/m.POSITIVE,'_owner_pure_positive')
abi=m.load(m.ROOT/latch.ABI,'_owner_pure_abi')
adapter=m.load(m.ROOT/m.HERE/'adapters.py','_owner_pure_adapter')
rt=positive.rt


def frozen(revision,path):
    result=subprocess.run(['git','show',revision+':'+path],cwd=m.ROOT,
                          text=True,capture_output=True,check=True)
    if result.stderr: raise ValueError('unexpected Git stderr')
    return result.stdout


class Controls(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.inputs={path:frozen(revision,path) for revision,path in (
            (m.BASE,m.OLD+'legacy/candidate.vive'),
            (m.BASE,m.OLD+'preserved/provider.vive'),
            (m.BASE,m.OLD+'legacy/observations.json'),
            (m.BOUNDARY,m.HERE+'boundaries/cases.json'),
            (m.ADAPTER,m.HERE+'adapters.py'),
            (m.ADAPTER,m.HERE+'observer.c'),
            (m.ADAPTER,m.OLD+'observer.c'),
            (m.ADAPTER,m.OLD+'reference.py'))}
        cls.original=rt.decode(cls.inputs[m.OLD+'legacy/observations.json'])
        cls.boundaries=rt.decode(cls.inputs[m.HERE+'boundaries/cases.json'])

    def setUp(self):
        self.loaded_modules = set(sys.modules)
        self.no_process=patch('subprocess.Popen',side_effect=AssertionError('pure checks cannot launch actors'))
        self.no_process.start();self.addCleanup(self.no_process.stop)
        self.rows,self.scripts,self.units=m.groups(self.original,self.boundaries,abi,adapter._legacy)
        self.by_id={r['id']:r for r in self.rows}

    def receiver_plan(self):
        out=HERE/'never-created-plan'
        for script in self.scripts.values():script['path']=out/'scripted'/script['id']/'provider.vive'
        for unit in self.units:
            unit['directory']=out/'units'/unit['id'];unit['core']=unit['directory']/'generated.vive'
            for group in unit['groups']:
                group['path']=out/'reference'/unit['id']/group['script']['id']/'client.vive'
        r=SimpleNamespace(out=out,source=out/'inputs/source.vive',provider=out/'inputs/provider.vive',
            observer=out/'observer-tree'/m.HERE/'observer.c',units=self.units,scripts=self.scripts,abi=abi,
            tools=dict(python='/never/python',lake='/never/lake',cc='/never/cc'))
        return r,m.plan(r,latch)

    def test_exact_plan_and_fresh_product_inputs(self):
        r,plan=self.receiver_plan();counts=Counter(s['kind'] for s in plan)
        self.assertEqual(len(plan),528)
        self.assertEqual(len({s['label'] for s in plan}),528)
        self.assertEqual(counts,dict(version=2,admit=58,snapshot=58,**{
            'Source-check':1,'api':3,'emit':4,'Reference':38,'grant-denial':12,
            'export':4,'build':12,'native':336}))
        self.assertEqual(sum(len(s['argv'])-7 for s in plan if s['kind']=='Reference'),112)
        self.assertEqual(sum(bool(s.get('retire')) for s in plan),12)
        self.assertEqual(Counter(r['cohort'] for r in self.rows),dict(original20=20,informed36=36))
        self.assertEqual(len(self.scripts),14)
        for unit in self.units:
            exports=[s for s in plan if s.get('unit')==unit['id'] and s['kind']=='export']
            self.assertEqual(exports[0]['argv'][-2:],['--trust-foreign-module',str(r.provider)])
            denials=[s for s in plan if s.get('unit')==unit['id'] and s['kind']=='grant-denial']
            self.assertEqual([s['category'] for s in denials],['missing','Surface-path','importing-client'])
            self.assertEqual(denials[2]['argv'][-1],str(unit['core']))
            self.assertEqual(sum(len(g['rows']) for g in unit['groups']),len(unit['rows']))
            self.assertTrue(all(x['entry']==unit['entry'] for x in unit['rows']))
        builds=[s for s in plan if s['kind']=='build']
        self.assertEqual(sum('-fno-sanitize-recover=all' in s['argv'] for s in builds),4)
        self.assertFalse(r.out.exists())

    def test_all_frozen_source_and_literal_bytes_unchanged(self):
        for path,text in self.inputs.items():self.assertEqual((m.ROOT/path).read_text(),text,path)
        before=(deepcopy(self.original),deepcopy(self.boundaries))
        m.groups(self.original,self.boundaries,abi,adapter._legacy)
        self.assertEqual((self.original,self.boundaries),before)
        self.assertNotIn('surface.tools.native_frontend', sys.modules.keys() - self.loaded_modules)

    def test_exact_three_word_abi_rejects_masks_types_and_loans(self):
        for style in ('inline','shared'):
            inputs=[dict(ty=dict(kind='word'),entry=True,ok=True,err=True) for _ in range(3)]
            if style=='inline':
                for formal in inputs:formal['valueInput']=True
            outputs=[dict(ty=dict(kind='word'),entry=False,ok=True,err=False) for _ in range(3)]
            interface=dict(procedures=[dict(name='surface_export',params=[],keyParams=[],orderParams=[],
                formals=inputs+outputs)])
            item=dict(style=style,rows=self.rows,outputs=3);abi.check_abi(interface,item)
            for index,key,value in [(3,'err',True),(0,'entry',False),(0,'ok',False),
                (0,'valueInput',style!='inline'),(2,'loanFrom',0),(4,'ty',dict(kind='bool'))]:
                bad=deepcopy(interface);bad['procedures'][0]['formals'][index][key]=value
                with self.assertRaises(ValueError):abi.check_abi(bad,item)
        c='bool vive_loop(uint64_t a,uint64_t b,uint64_t c,uint64_t *x,uint64_t *y,uint64_t *z) { return true; }'
        rt.check_c_abi(c,item)
        for bad in (c.replace('uint64_t a','uint32_t a'),c.replace('uint64_t *x','uint64_t x'),
                    c.replace('uint64_t a','uint64_t *a'),c.replace(',uint64_t *z',''),c+'\n'+c):
            with self.assertRaises(ValueError):rt.check_c_abi(bad,item)

    def test_all_38_projections_reversible_and_import_only(self):
        r,_=self.receiver_plan();count=0
        for unit in self.units:
            relative=posixpath.relpath(str(r.provider),str(unit['core'].parent))
            text='import '+relative+'\n# fresh transport marker '+unit['id']+'\n# exact non-import bytes\n'
            for group in unit['groups']:
                result,changes=m.reference_projection(text,unit['core'],group['path'],r.provider,
                    group['script']['path'],rt)
                self.assertEqual(len(changes),1)
                self.assertEqual(result.splitlines()[1:],text.splitlines()[1:])
                self.assertEqual(changes[0]['target'],str(r.provider))
                self.assertEqual(changes[0]['chosen'],str(group['script']['path']))
                self.assertEqual(result.replace(changes[0]['after'],changes[0]['before'],1),text)
                count+=1
            with self.assertRaises(ValueError):
                m.reference_projection(text,unit['core'],unit['core'],r.source,r.provider,rt)
        self.assertEqual(count,38)
        self.assertFalse(r.out.exists())

    def test_raw_leaf_scripts_preserve_every_non_leaf_byte(self):
        source=self.inputs[m.OLD+'preserved/provider.vive']
        for script in self.scripts.values():
            controls=deepcopy(script['controls'])
            result=adapter.transform_provider(source,controls)
            changes=positive.raw_leaf_projection(source,result,adapter._legacy)
            self.assertEqual([x['name'] for x in changes],['raw_open','raw_read','raw_close'])
            self.assertEqual(controls,script['controls'])
            self.assertEqual(self.inputs[m.OLD+'preserved/provider.vive'],source)
            with self.assertRaises(ValueError):
                positive.raw_leaf_projection(source,result+'# non-leaf mutation\n',adapter._legacy)

    def test_reference_fault_errors_and_absent_payload_stay_distinct(self):
        for row in self.rows:
            literal=deepcopy(row['Reference_literal']);m.check_reference([literal],[row],rt.same)
            for key,value in [('fault','actual Core Fault'),('ok',not literal['ok'])]:
                bad=deepcopy(literal);bad[key]=value
                with self.assertRaises(ValueError):m.check_reference([bad],[row],rt.same)
        row=self.by_id['read-error-zero'];bad=deepcopy(row['Reference_literal']);bad['words']=[]
        with self.assertRaises(ValueError):m.check_reference([bad],[row],rt.same)
        bad=deepcopy(row['Reference_literal']);bad['words'][1]=None
        with self.assertRaises(ValueError):m.check_reference([bad],[row],rt.same)
        with self.assertRaises(ValueError):rt.decode('{"ok":true,"ok":false}')
        for token in ('NaN','1.0'):
            with self.assertRaises(ValueError):rt.decode(token)

    def test_native_owner_identity_sentinels_and_cleanup_sensitive(self):
        ids=['zero-exit-retains-trap-cleanup','zero-exit-cleanup-refuses','caller-early-return',
             'invalid-read-payload','condition-trap-before-read','zero-iterations',
             'CC-provider-run-close-ok1','CC-provider-early-close-ok1',
             'CC-provider-run-close-err64','CC-provider-run-read-err64',
             'CC-provider-run-condition-trap-close-ok1','CC-provider-run-condition-trap-close-err64',
             'CC-provider-run-both-0-63','CC-provider-run-both-63-0']
        for row in self.rows:m.check_native(deepcopy(row['native_literal']),row,rt.same)
        for ident in ids:
            row=self.by_id[ident];literal=row['native_literal']
            for key,value in [('finalizations',2),('close_attempts',2),('live',1),
                              ('outputs_after',[0,0,0] if not literal['ok'] else [91,92,93])]:
                bad=deepcopy(literal);bad[key]=value
                with self.assertRaises(ValueError):m.check_native(bad,row,rt.same)
            bad=deepcopy(literal);bad['physical']['logical_native_token']=99
            with self.assertRaises(ValueError):m.check_native(bad,row,rt.same)

    def test_grants_require_exact_provider_diagnostic(self):
        provider=m.ROOT/'not-created-provider.vive'
        correct=SimpleNamespace(returncode=1,stdout='',stderr=
            "foreign symbol 'vloop_open' requires host trust for declaring module "+repr(str(provider)))
        m.check_denial(correct,provider)
        for key,value in [('returncode',True),('returncode',2),('stdout','unchecked C'),
                          ('stderr','requires host trust'),('stderr',correct.stderr.replace('not-created','wrong'))]:
            bad=deepcopy(correct);setattr(bad,key,value)
            with self.assertRaises(ValueError):m.check_denial(bad,provider)

    def test_receiver_reuses_guard_atomic_save_and_retirement_without_old_constructor(self):
        C=m.receiver_class(latch,positive);Base=C.__bases__[0]
        for name in ('guard','save','retire','binary_identity','retain','git'):
            self.assertIs(getattr(C,name),getattr(Base,name))
        args=SimpleNamespace()
        def initialize(self,args,*unused):
            self.data={};self.save=lambda:None
            self.test_fixture_revision=args.fixture_revision
        with patch.object(Base,'__init__',initialize):
            receiver=C(args,{},None,abi)
        self.assertEqual(receiver.test_fixture_revision,m.BASE)
        self.assertEqual(args.phase,'owner-regression')
        self.assertEqual(receiver.data['format'],'fresh-Source-owner-regression-1')
        self.assertEqual(latch.CORE_BUILD,'d849cd99a4ea858dd157f01205877370f6e8599e')


if __name__=='__main__':unittest.main()
