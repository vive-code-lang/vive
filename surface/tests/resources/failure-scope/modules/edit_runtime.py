#!/usr/bin/env python3
"""Real CLI edit to Core to Reference/native execution against frozen oracles."""
import argparse
import importlib
import json
import os
from pathlib import Path
import subprocess
import sys

ROOT=Path(__file__).resolve().parents[5]
sys.path.insert(0,str(ROOT))
r=importlib.import_module('surface.tests.resources.failure-scope.modules.check')
fixtures,scopes,native,reference,BASE,CORE=r.fixtures,r.scopes,r.native,r.reference,r.BASE,r.CORE


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--lake',type=Path,required=True)
    p.add_argument('--core-tools-built-from',required=True)
    p.add_argument('--artifacts',type=Path,required=True)
    args=p.parse_args();out=args.artifacts.resolve();out.mkdir(parents=True,exist_ok=False)
    lake=args.lake.absolute();tools=CORE/'.lake/build/bin'
    pin=subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip()
    built=subprocess.check_output(['git','rev-parse',args.core_tools_built_from],cwd=ROOT,text=True).strip()
    assert not subprocess.check_output(['git','diff',built,pin,'--','core'],cwd=ROOT,text=True).strip()
    assert not subprocess.check_output(['git','status','--porcelain','--','core','surface/compiler','surface/tools',
        str(r.HERE.relative_to(ROOT))],cwd=ROOT,text=True).strip()
    frozen=json.loads((r.HERE/'public-cases.json').read_text());case=frozen['root_edit']
    data=dict(status='running',source_revision=pin,core_tools_built_from=built,source_dirty=False,
        route='actual normal CLI inspect/apply/export, admitted Core, scripted Reference and native',
        scope='One frozen root-body edit across both policies and emitters. Physical and scripted observations are distinct; no general native proof, async cleanup or token claim.',
        commands=[],edits=[],runs=[],native_observations=0,reference_observations=0)
    def save():
        tmp=out/'report.tmp';tmp.write_text(json.dumps(data,indent=2)+'\n');tmp.replace(out/'report.json')
    def norm(s):return str(s).replace(str(out),'$RUNS').replace(str(lake),'$LAKE').replace(str(ROOT),'$VIVE_ROOT')
    def run(label,argv,stdin=None,cwd=ROOT,emission=False):
        result=subprocess.run(list(map(str,argv)),cwd=cwd,input=stdin,capture_output=True,text=True,timeout=180,
            env={**os.environ,'ASAN_OPTIONS':'detect_leaks=1','UBSAN_OPTIONS':'halt_on_error=1'})
        data['commands'].append(dict(label=label,argv=[norm(a) for a in argv],exit_code=result.returncode,
            stderr=norm(result.stderr),**({'stdout_bytes':len(result.stdout.encode())} if emission else {'stdout':norm(result.stdout)}),
            **({'stdin':stdin} if stdin else {})));save()
        assert result.returncode==0 and not result.stderr,(label,result.stdout,result.stderr)
        return result.stdout
    save()
    try:
        for policy in frozen['policies']:
            for strategy in ('inline','shared'):
                for kind in ('native','reference'):
                    label=policy+'-'+strategy+'-'+kind;directory=out/label;directory.mkdir()
                    surface=directory/'surface';surface.mkdir();entry=fixtures.write(surface,policy)
                    provider=directory/'provider.vive'
                    if kind=='native':provider.write_text(scopes.moved_imports((BASE/'provider.vive').read_text(),BASE,directory))
                    else:
                        text=(BASE/'scripted.vive.in').read_text()
                        for old,new in {'@CHOICE_IMPORT@':os.path.relpath(native.PEER/'choice.vive',directory),
                            '@FAIL_OPEN@':'0','@FAIL_FIRST_OWNER@':'0','@FAIL_SECOND_OWNER@':'0','@BEHAVIOR@':'0'}.items():text=text.replace(old,new)
                        assert '@' not in text;provider.write_text(text)
                    options=['--core-library',provider,'--core-query','compiled','--lake',lake]
                    for stage in ('before','after'):
                        key=label+'-'+stage
                        if stage=='after':
                            original=entry.read_text();dependencies={p:p.read_bytes() for p in surface.glob('*.vive') if p!=entry}
                            before=json.loads(run(key+'-inspect',[ROOT/'surface/vive','edit','inspect',entry,'--entry','run',*options]))
                            assert before['validation']=='surface-check-passed' and before['core_admission']=='not-run'
                            body=directory/'body.txt';body.write_text(case['body'])
                            reply=json.loads(run(key+'-apply',[ROOT/'surface/vive','edit','apply',entry,'--entry','run',*options,
                                '--expect',before['revision'],'--body-file',body]))
                            assert reply['status']=='applied' and reply['revision']!=before['revision'] and reply['core_admission']=='not-run'
                            assert entry.read_text()==original.replace(before['body'],case['body'],1)
                            assert all(p.read_bytes()==text for p,text in dependencies.items())
                            data['edits'].append(dict(policy=policy,strategy=strategy,receiver=kind,
                                inspection=before,application=reply,one_root_body_only=True));save()
                        program=directory/(stage+'.vive')
                        run(key+'-emit',[ROOT/'surface/vive','emit-core-export',entry,'--entry','run',*options,
                            '--calls',strategy,'--output',program])
                        run(key+'-admit',[tools/'vive','check',program])
                        if kind=='native':
                            c=run(key+'-export',[tools/'nativeC','export',program,'surface_export','vive_observe',
                                '--trust-foreign-module',native.PEER/'handles.vive','--trust-foreign-module',provider],emission=True)
                            (directory/'generated.c').write_text(c)
                            for mode,flags in native.MODES.items():
                                binary=directory/(stage+'-'+mode)
                                run(key+'-'+mode+'-build',['clang-18','-std=c11',*flags,'-I',CORE/'runtime',
                                    '-I',native.PEER,'-I',directory,BASE/'host.c',BASE/'provider.c','-o',binary])
                                actual=[native.decode(line) for line in run(key+'-'+mode+'-run',[binary],
                                    stdin=' '.join(map(str,case['input']+[-1,0,0,0]))+'\n').splitlines()]
                                assert actual==[case['native_'+stage]],(key,mode,actual)
                                data['runs'].append(dict(policy=policy,strategy=strategy,receiver=kind,stage=stage,mode=mode,observations=actual))
                                data['native_observations']+=1;save()
                        else:
                            actual=[reference.decode_reference(line) for line in run(key+'-run',
                                [lake,'env','lean','--run',BASE/'Trace.lean',program,'surface_export'],cwd=CORE,
                                stdin=' '.join(map(str,case['input']))+' none\n').splitlines()]
                            assert actual==[case['reference_'+stage]],(key,actual)
                            data['runs'].append(dict(policy=policy,strategy=strategy,receiver=kind,stage=stage,mode='scripted',observations=actual))
                            data['reference_observations']+=1;save()
        for kind in ('native','reference'):assert data[kind+'_observations']==case['execution_counts'][kind]
        assert len(data['edits'])==8
        data['status']='passed';save();print('PASS: actual root edits, 8 Reference / 24 native before/after observations')
    except BaseException:
        data['status']='failed';save();raise


if __name__=='__main__':main()
