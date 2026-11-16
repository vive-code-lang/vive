#!/usr/bin/env python3
"""Actual declaration-backed qualification of the internal standalone loader."""
import argparse
import importlib
import json
import os
from pathlib import Path
import subprocess
import sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[3]
sys.path.insert(0,str(ROOT))
receiver=importlib.import_module('surface.tests.resources.failure-scope.check')
API_FUNCTION={'run':{'parameters':[['a','Arm'],['b','Arm'],['x','Value'],['y','Value'],['flow','Flow']],
                     'result':{'Result':['Total','Code']}}}
API_DOMAINS={'Arm':[0,1],'Value':[0,255],'Flow':[0,3],'Total':[0,65790],'Code':[0,4]}
NATIVE_SCOPE='The native research profile checks authored files, source overrides, API and context. The ordinary CLI independently checks each admitted source.'
SCOPE='Internal standalone loader/API/context qualification; emitted Core equals the isolated control. No normal syntax admission, new native execution or provider-behavior proof.'


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--artifacts',type=Path,required=True)
    p.add_argument('--core-tools-built-from',required=True)
    p.add_argument('--lake',type=Path,required=True)
    p.add_argument('--normal',action='store_true',help='qualify the ordinary check/API/context/export commands')
    args=p.parse_args();out=args.artifacts.resolve();out.mkdir(parents=True,exist_ok=False)
    pin=subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip()
    assert pin==subprocess.check_output(['git','rev-parse',args.core_tools_built_from],cwd=ROOT,text=True).strip()
    assert not subprocess.check_output(['git','status','--porcelain','--','core','surface/tests/native.py',
        'surface/tools',str(HERE.relative_to(ROOT))],cwd=ROOT,text=True).strip()
    lake=args.lake.absolute();tools=ROOT/'core/.lake/build/bin'
    report=dict(status='running',source_revision=pin,core_tools_built_from=pin,working_changes=[],surface_frontend='lean',
                scope=('Normal Surface CLI/API/context/provider qualification; finite evidence only.' if args.normal else NATIVE_SCOPE),public_admission=args.normal,commands=[],positive=[],negative=[],snapshots=[])
    def save(): (out/'report.json').write_text(json.dumps(report,indent=2)+'\n')
    def norm(text):return text.replace(str(out),'$RUNS').replace(str(lake),'$LAKE').replace(str(ROOT),'$VIVE_ROOT')
    def run(label,argv,expected=0,stderr_json=False):
        try:
            result=subprocess.run(list(map(str,argv)),cwd=ROOT,capture_output=True,text=True,timeout=180)
        except subprocess.TimeoutExpired:
            report['commands'].append(dict(label=label,outcome='timeout'));save();raise
        report['commands'].append(dict(label=label,argv=[norm(str(a)) for a in argv],exit_code=result.returncode,
                                      stdout=norm(result.stdout),stderr=norm(result.stderr)))
        save();assert result.returncode==expected,(label,result.stdout,result.stderr)
        if stderr_json:assert not result.stdout;return json.loads(result.stderr)
        assert not result.stderr,(label,result.stderr)
        return result.stdout
    def query(provider,label):
        run(label+'-core-check',[tools/'vive','check',provider])
        text=run(label+'-declarations',[tools/'declarations',provider])
        interface=provider.with_suffix('.json');interface.write_text(text);return interface
    def helper(label,client,provider,interface,action='qualify',expected=0):
        if args.normal and action not in ('qualify','boundaries'):
            if action=='context':
                argv=[sys.executable,ROOT/'surface/tools/context.py',client,'--entry','run',
                      '--core-library',provider,'--lake',lake]
                value=run(label,argv,expected,stderr_json=expected!=0)
            else:
                command='emit-core-export' if action in ('inline','shared') else action
                argv=[ROOT/'surface/vive',command,client,'--core-library',provider,
                      '--core-query','compiled','--lake',lake]
                if action in ('api','inline','shared'):argv+=['--entry','run']
                if action in ('inline','shared'):argv+=['--calls',action,'--output',client.parent/(action+'.vive')]
                value=run(label,argv,expected,stderr_json=expected!=0)
            if not value and action in ('inline','shared'):
                assert (client.parent/(action+'.vive')).read_text()
                return {'status':'emitted'}
            return value if isinstance(value,dict) else json.loads(value)
        return json.loads(run(label,[sys.executable,HERE/'loader.py',client,'--provider',provider,
            '--interface',interface,'--action',action]+(['--normal'] if args.normal else []),expected))
    def api(value):
        assert value['functions']==API_FUNCTION and value['domains']==API_DOMAINS
        assert 'resources' not in value
    try:
        original=(receiver.BASE/'provider.vive').read_text()
        provider=out/'provider.vive'
        provider.write_text(receiver.moved_imports(original,receiver.BASE,out))
        interface=query(provider,'base')
        _,base=receiver.corpus();_,extra=receiver.admission_corpus()
        forms={name:f for name,f in {**base,**extra}.items() if f['admission']=='admit'}
        assert len(forms)==8
        for name,form in forms.items():
            directory=out/name;directory.mkdir();client=directory/'client.vive';client.write_text(form['source'])
            value=helper(name+'-loader',client,provider,interface)
            assert value['status']=='experimental-loader-qualified' and value['source_unchanged']
            api(value['api'])
            assert value['contexts']['source']['files']=={'client.vive':form['source']}
            assert 'using ' in value['contexts']['structured']['functions']['run']['body']
            for strategy in ('inline','shared'):
                assert value['emitted'][strategy]['mappings']>0
                run(name+'-'+strategy+'-admit',[tools/'vive','check',directory/(strategy+'.vive')])
            if args.normal:
                for action in ('check','api','inline','shared'):
                    public=helper(name+'-normal-'+action,client,provider,interface,action)
                    if action=='api':api(public)
                for mode in ('structured','source','auto'):
                    public=json.loads(run(name+'-context-'+mode,[sys.executable,ROOT/'surface/tools/context.py',
                        client,'--entry','run','--core-library',provider,'--lake',lake,'--format',mode]))
                    assert public==value['contexts'][mode]
            else:
                public=json.loads(run(name+'-normal-check',[ROOT/'surface/vive','check',client,
                    '--core-library',provider,'--core-query','compiled','--lake',lake]))
                assert public['status']=='checked'
            report['positive'].append(dict(id=name,receipt=name+'-loader'))
        template=(HERE/'client.vive.in').read_text()
        negatives=json.loads((HERE/'loader-cases.json').read_text())['negative']
        for case in negatives:
            if case['id']=='stale-checked-source':continue
            directory=out/case['id'];directory.mkdir();client=directory/'client.vive';source=template
            if case['id']=='imported-marker-body':
                source='module client; import worker as w; pub run()->Bool { return true; }'
                (directory/'worker.vive').write_text(template.replace('module failure_scope_candidate;','module worker;'))
            elif case['id']=='root-marker-with-import':
                source=source.replace('module failure_scope_candidate;','module failure_scope_candidate; import leaf as q;')
                (directory/'leaf.vive').write_text('module leaf; pub ping()->Bool { return true; }')
            elif case['id']=='public-resource-marker':source=source.replace('resource HeldChoice','pub resource HeldChoice')
            elif case['id']=='mixed-private-operation':source+='\nfinish = core.fixture_choice();\n'
            else:raise AssertionError('unknown frozen case')
            client.write_text(source)
            value=helper(case['id'],client,provider,interface,'check',2)
            expected='S_VISIBILITY' if case['id'] in ('imported-marker-body','root-marker-with-import') else case['code']
            assert value['diagnostic']['code']==expected and value['diagnostic']['source']==case['source']
            report['negative'].append(dict(id=case['id'],receipt=case['id']))
        bounds=out/'boundaries';bounds.mkdir();client=bounds/'client.vive';client.write_text(template)
        value=helper('source-boundaries',client,provider,interface,'boundaries')
        assert value['stale']['code']=='S_STALE' and value['source_unchanged'];api(value['override_api'])
        assert value['editor_refusal']=='E_STALE'
        report['boundaries']=value
        snapshot=out/'snapshot';snapshot.mkdir();client=snapshot/'client.vive';client.write_text(template)
        provider=snapshot/'provider.vive'
        good=receiver.moved_imports(original,receiver.BASE,snapshot)
        start=good.index('proc close_choice in ')
        bad=good[:start]+('proc close_choice in owner:HeldChoice done?:word code?:word ok done err owner code\n'
                         '  set code 4\n  return err\nend\n')
        for state,text in (('consuming',good),('retaining',bad),('restored',good)):
            provider.write_text(text);interface=query(provider,'snapshot-'+state)
            for action in ('check','api','context','inline','shared'):
                label='snapshot-'+state+'-'+action
                value=helper(label,client,provider,interface,action,2 if state=='retaining' else 0)
                if state=='retaining':
                    assert value['diagnostic']['code']=='S_LIBRARY'
                    assert 'close_choice' in value['diagnostic']['message']
                elif action=='api':api(value)
                report['snapshots'].append(dict(state=state,action=action,receipt=label))
        report.update(status='passed',positive_source_forms=8,source_refusals=4,core_emissions_admitted=16,
                      provider_snapshot_commands=15,source_boundaries_checked=True)
        save();print('PASS: 8 loader/API/context forms, 16 Core admissions, 4 source refusals and 15 provider snapshot commands')
    except BaseException:
        report['status']='failed';save();raise


if __name__=='__main__':main()
