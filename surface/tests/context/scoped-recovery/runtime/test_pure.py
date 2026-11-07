"""Independent pretarget controls only. No Source/Core/factory/process import."""
import ast
from copy import deepcopy
import builtins
import json
from pathlib import Path
import subprocess
import sys
import tempfile
from types import ModuleType, SimpleNamespace
import unittest
from unittest.mock import patch

HERE=Path(__file__).resolve().parent
ROOT=next(p for p in HERE.parents if (p/'surface/AGENTS.md').is_file())
ATTEMPTS=[]

def forbidden(*args,**kwargs):
    ATTEMPTS.append(str(args[:1]));raise RuntimeError('Popen/projection/factory forbidden in pure controls')

def audit(event,args):
    if event in ('subprocess.Popen','os.system','os.posix_spawn','socket.connect'):
        forbidden(event)
sys.addaudithook(audit)
_original_import=builtins.__import__
def safe_import(name,*args,**kwargs):
    if name=='surface' or name.startswith('surface.') or name in ('runtime','replay'):
        forbidden(name)
    return _original_import(name,*args,**kwargs)

with patch.object(subprocess,'Popen',forbidden),patch.object(builtins,'__import__',safe_import):
    receiver=ModuleType('_recovery_driver_pure');receiver.__file__=str(HERE/'check.py')
    exec(compile((HERE/'check.py').read_bytes(),receiver.__file__,'exec',dont_inherit=True),receiver.__dict__)
d=receiver.d
PACKET=d.decode((ROOT/'surface/tests/context/scoped-recovery/runtime/OBSERVATIONS.json').read_bytes())

class Pure(unittest.TestCase):
    def refused(self,fn,*args,**kwargs):
        with self.assertRaises(ValueError):fn(*args,**kwargs)

    def test_real_file_artifact_and_external_receipt_recording(self):
        with tempfile.TemporaryDirectory(prefix='vive-recovery-recorder-') as directory:
            root=Path(directory).resolve()
            fake=receiver.Receiver.__new__(receiver.Receiver)
            fake.out=root/'output';fake.out.mkdir()
            fake.protected={};fake.report={'files':[],'inputs':[]}
            raw=b'{"independent":true}\n'
            artifact=fake.keep(fake.out/'nested/input.json',raw,'literal-artifact')
            self.assertEqual(artifact.read_bytes(),raw)
            self.assertEqual(fake.report['files'][0],{'role':'literal-artifact',**receiver.facts(artifact)})
            self.refused(fake.keep,artifact,raw,'collision')
            supplied=root/'selected.json';supplied.write_bytes(raw)
            value=fake.external(supplied,{'bytes':len(raw),'blob':d.blob(raw)},'selected-receipt')
            self.assertEqual(value,{'independent':True})
            self.assertEqual(fake.report['inputs'][0],{'role':'selected-receipt',**receiver.facts(supplied)})
            retained=fake.out/'prerequisites/selected-receipt.json'
            self.assertEqual(retained.read_bytes(),raw)
            self.assertIn(retained,fake.protected)
            self.assertEqual(ATTEMPTS,[])

    def test_Source_check_counts_include_resource_declarations(self):
        with tempfile.TemporaryDirectory(prefix='vive-recovery-check-status-') as directory:
            root=Path(directory).resolve()
            for edition,count,bodies in [('main',6,3),('wrapper9-neighbor',6,3),('shadow-neighbor',4,1)]:
                for offered in (count,bodies,True):
                    path=root/(edition+'-'+str(offered)+'.json')
                    mode={'optimization':0,'expected':0,'interpreter':'/selected/python',
                          'dont_write_bytecode':True,'compiler_modules_loaded':[]}
                    path.write_text(json.dumps(mode))
                    fake=receiver.Receiver.__new__(receiver.Receiver)
                    fake.tools={'python':'/selected/python'};fake.protected={}
                    fake.report={'files':[],'commands':[{'validated':False}]};fake.save=lambda:None
                    reply={'status':'checked','ownership_validated':True,'profile':'scalar-0',
                           'functions':offered,'core_admission':'not-run','experimental_word_outcomes':False}
                    spec={'kind':'Source','action':'check','mode_evidence':str(path)}
                    done=SimpleNamespace(stdout=json.dumps(reply).encode())
                    if type(offered) is int and offered==count:
                        fake.dispatch(spec,done,{'edition':edition})
                        self.assertTrue(fake.report['commands'][0]['validated'])
                    else:
                        self.refused(fake.dispatch,spec,done,{'edition':edition})
                        self.assertFalse(fake.report['commands'][0]['validated'])
            self.assertEqual(ATTEMPTS,[])

    def test_complete_manual_data_and_actor_inventory(self):
        rows=d.rows(PACKET);self.assertEqual(len(rows),32)
        groups=d.groups(PACKET);plan=d.actor_plan(groups)
        self.assertEqual(len(groups),18);self.assertEqual(len(plan),662)
        expected={'Source':30,'check':215,'snapshot':21,'denial':50,'export':19,'build':37,'Reference':97,'native':193}
        self.assertEqual({k:sum(x['kind']==k for x in plan) for k in expected},expected)
        self.assertEqual(sum(len(g['rows']) for g in groups),96)
        self.assertEqual([sum(r['cohort']==c for r in rows) for c in ('original-ten-main','three-informed-neighbors','separate-three-additions')],[20,6,6])
        for r in rows:
            for backend,key in [('Reference','expected_reference'),('native','expected_native_REPORT')]:
                expected=r[key];raw=json.dumps(expected).encode()+b'\n'
                self.assertEqual(d.observation(backend,raw,b'',0,expected),expected)

    def test_missing_or_reordered_case_stops_plan(self):
        missing=deepcopy(PACKET);missing['rows'].pop();self.refused(d.groups,missing)
        reordered=deepcopy(PACKET);reordered['rows'][0:2]=reversed(reordered['rows'][0:2]);self.refused(d.groups,reordered)
        bad=deepcopy(PACKET);bad['rows'][0]['provider']['open_refused']=0;self.refused(d.rows,bad)
        bad=deepcopy(PACKET);bad['rows'][0]['inputs'][0]=True;self.refused(d.rows,bad)

    def test_all_wire_types_strict_and_faults_not_traps(self):
        row=next(r for r in PACKET['rows'] if r['expected_reference']['ok'] is False)
        expected=row['expected_reference'];valid=json.dumps(expected).encode()
        self.refused(d.observation,'Reference',valid,b'',1,expected)
        self.refused(d.observation,'Reference',valid,b'diagnostic',0,expected)
        self.refused(d.observation,'Reference',valid+b'\n'+valid,b'',0,expected)
        changed=deepcopy(expected);changed['fault']='CoreFault: raw provider';self.refused(d.observation,'Reference',json.dumps(changed).encode(),b'',0,expected)
        positive=deepcopy(PACKET['rows'][0]['expected_reference']);positive['words'][0]=False
        self.refused(d.observation,'Reference',json.dumps(positive).encode(),b'',0,PACKET['rows'][0]['expected_reference'])
        for raw in (b'{"ok":true,"ok":false}',b'{"x":NaN}',b'{"x":1.0}'):
            self.refused(d.decode,raw)
        self.assertEqual(d.decode(b'{"elapsed":1.25}',metadata=True),{'elapsed':1.25})

    def test_false_writes_events_and_exact_physical_owner(self):
        trap=next(r for r in PACKET['rows'] if r['expected_native_REPORT']['ok'] is False)['expected_native_REPORT']
        bad=deepcopy(trap);bad['outputs_after'][0]=0
        self.refused(d.observation,'native',json.dumps(bad).encode(),b'',0,trap)
        good=next(r for r in PACKET['rows'] if len(r['expected_native_REPORT']['events'])==3)['expected_native_REPORT']
        for key,value in [('events',list(reversed(good['events']))),('live',False)]:
            bad=deepcopy(good);bad[key]=value;self.refused(d.observation,'native',json.dumps(bad).encode(),b'',0,good)
        for key,value in [('logical_native_token',2),('read_and_close_use_exact_opened_file',False),('live_at_each_read',[0])]:
            bad=deepcopy(good);bad['physical'][key]=value;self.refused(d.observation,'native',json.dumps(bad).encode(),b'',0,good)
        noopen=next(r for r in PACKET['rows'] if r['id'].startswith('R10'))['expected_native_REPORT']
        self.assertIsNone(noopen['physical']['live_before_open']);self.assertIsNone(noopen['physical']['live_after_open'])
        bad=deepcopy(noopen);bad['physical']['live_before_open']=0
        self.refused(d.observation,'native',json.dumps(bad).encode(),b'',0,noopen)

    def test_wrong_keep_and_ignored_code_mutant_distinguish_intended(self):
        before=next(r for r in PACKET['rows'] if r['id'].startswith('R03') and r['version']=='before')
        intended=next(r for r in PACKET['rows'] if r['id'].startswith('R03') and r['version']=='intended')
        for backend,key in [('Reference','expected_reference'),('native','expected_native_REPORT')]:
            raw=json.dumps(before[key]).encode();d.observation(backend,raw,b'',0,before[key]);self.refused(d.observation,backend,raw,b'',0,intended[key])
        seed=(ROOT/'surface/tests/context/scope-origins/before.vive').read_text()
        after=(ROOT/'surface/tests/context/scoped-recovery/candidate-main.vive').read_text()
        body=(ROOT/'surface/tests/context/scoped-recovery/worker.body').read_text()
        a,b=receiver.literal_body_span(seed,'worker')
        self.assertEqual(seed[:a]+body[:-1]+seed[b:],after)
        c,e=receiver.literal_body_span(after,'worker')
        self.assertEqual(after[:c]+seed[a:b]+after[e:],seed)
        self.refused(receiver.literal_body_span,seed,'missing')
        ctrl=PACKET['controls']['ignored_Code64'];intended=next(r for r in PACKET['rows'] if r['id'].startswith('A03') and r['version']=='intended')
        for backend,wrong,key in [('Reference','expected_wrong_reference','expected_reference'),('native','expected_wrong_native_REPORT','expected_native_REPORT')]:
            raw=json.dumps(ctrl[wrong]).encode();d.observation(backend,raw,b'',0,ctrl[wrong]);self.refused(d.observation,backend,raw,b'',0,intended[key])

    def test_actual_CABI_types_and_order(self):
        valid='bool vive_r2_entry(uint64_t x0, uint64_t * restrict x1, uint64_t *x2) { return true; }'
        d.c_abi(valid)
        for wrong in (valid.replace('bool ','uint64_t ',1),valid.replace('uint64_t x0','uint64_t *x0'),valid.replace('uint64_t *x2','uint32_t *x2'),valid.replace(', uint64_t *x2',''),valid+valid):self.refused(d.c_abi,wrong)

    def test_source_metadata_and_API_projection(self):
        provider={'nominals':[],'procedures':[]}
        text='proc surface_export in val arg:word tag?:word result?:word ok = tag result err =\nend\n'
        inline=receiver.source_interface(text,provider,'inline');self.assertIs(inline['procedures'][0]['formals'][0]['valueInput'],True)
        shared=receiver.source_interface(text.replace('val ',''),provider,'shared');self.assertNotIn('valueInput',shared['procedures'][0]['formals'][0])
        self.refused(receiver.source_interface,text,provider,'shared')
        # Independent protocol-only full API literal; no private receipt needed.
        full=dict(profile='scalar-0',module='projection_control',
            domains={'Byte':[0,63],'Code':[0,63],'Done':[0,0],'Wide':[0,255]},
            functions={'run':{'parameters':[['work_code','Code']],'result':{'Result':['Byte','Code']}},
                       'fallback_trap':{'parameters':[['wide','Wide']],'result':{'Result':['Byte','Code']}}},
            fingerprint='a'*64)
        value=receiver.selected_api(full)
        self.assertEqual(set(value['functions']),{'run'});self.assertEqual(value['domains'],{'Byte':[0,63],'Code':[0,63]})
        self.assertIn('Done',full['domains']);self.assertNotIn('Done',value['domains'])
        counterfeit=deepcopy(full);counterfeit['unknown']=True;self.refused(receiver.selected_api,counterfeit)

    def test_import_projection_only_and_full_registered_argv(self):
        source=Path('/owned/unit/core.vive');provider=Path('/owned/Core/provider.vive');target=Path('/owned/unit/Ref/client.vive');replacement=Path('/owned/unit/Ref/provider.vive')
        text='import ../Core/provider.vive\nproc run in val a:word b?:word c?:word ok = b c err =\nend\n'
        transformed,proof=d.project_import(text,source,target,provider,replacement)
        self.assertEqual(transformed.replace(proof['after'],proof['before'],1),text)
        self.refused(d.project_import,text.replace('../Core/provider','../other'),source,target,provider,replacement)
        fake=receiver.Receiver.__new__(receiver.Receiver);fake.groups=d.groups(PACKET);fake.root=ROOT;fake.out=Path('/owned/run');fake.reader=provider;fake.source_actor=Path('/trusted/source-actor.py');fake.env={'LEAN_NUM_THREADS':'1'}
        fake.tools=dict(python='/trusted/python',lake='/trusted/lake',lean='/trusted/lean',vive='/trusted/vive',declarations='/trusted/declarations',nativeC='/trusted/nativeC',cc='/trusted/cc')
        for g in fake.groups:
            g.update(core=source,source_path=Path('/trusted/Source/'+g['id']),unity=Path('/owned/'+g['id']+'/unity.c'),binaries={m:Path('/owned/'+g['id']+'/'+m) for m in d.MODES})
            for row in g['rows']:row.update(_script=replacement,_client=target)
        ctrl=PACKET['controls']['ignored_Code64']
        fake.mutant=dict(id='ignored-Code64',entry='run',core=source,source_path=source,unity=Path('/owned/mutant/unity.c'),binaries={'O2':Path('/owned/mutant/O2')},rows=[dict(inputs=ctrl['inputs'],provider=ctrl['provider'],_script=replacement,_client=target)])
        plan=fake.register_plan();self.assertEqual(len(plan),662)
        self.assertEqual(sum(x['kind']=='build' and '-O0' in x['argv'] for x in plan),18)
        self.assertEqual(sum(x['kind']=='build' and '-O2' in x['argv'] for x in plan),19)
        self.assertTrue(all(x['argv'][1:3]==['export',str(source)] for x in plan if x['kind']=='export'))
        self.assertTrue(all(x['argv'][-1]==str(provider) for x in plan if x['kind']=='export'))
        self.assertTrue(all(x['argv'][1]=='-B' and '--expect-optimize' in x['argv'] and x['argv'][x['argv'].index('--expect-optimize')+1]=='0' for x in plan if x['kind']=='Source'))
        self.assertEqual(len({x['binary'] for x in plan if x['kind']=='build'}),37)

    def test_exact_authority_object_and_parser_fail_closed(self):
        raw=b'{"closed":true}\n';row={'bytes':len(raw),'blob':d.blob(raw)}
        receiver.exact_object(raw,row,'literal')
        for changed in ({**row,'bytes':True},{**row,'blob':'0'*40}):self.refused(receiver.exact_object,raw,changed,'literal')
        self.refused(d.pin,'d51cd67c0');self.refused(d.word,False);self.refused(d.word,-1)
        self.assertEqual(d.word(2**64-1),2**64-1)
        self.assertEqual(receiver.before_without_completion({'bytes':1,'completed_build':False}),{'bytes':1})
        # No receiver construction/preflight/factory was needed for these controls.
        tree=ast.parse((HERE/'check.py').read_bytes())
        self.assertFalse(any(isinstance(n,ast.ImportFrom) and (n.module or '').startswith('surface') for n in ast.walk(tree)))
        self.assertEqual(ATTEMPTS,[])

if __name__=='__main__':
    with patch.object(subprocess,'Popen',forbidden),patch.object(builtins,'__import__',safe_import):
        unittest.main()
