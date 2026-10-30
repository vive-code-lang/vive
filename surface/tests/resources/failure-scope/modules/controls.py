#!/usr/bin/env python3
"""Execute admitted wrong-policy programs against both literal policy oracles."""
import argparse
import importlib
import json
import os
from pathlib import Path
import subprocess
import sys

ROOT=Path(__file__).resolve().parents[5]
sys.path.insert(0,str(ROOT))
receiver=importlib.import_module('surface.tests.resources.failure-scope.modules.check')
fixtures,scopes=receiver.fixtures,receiver.scopes
native,reference,BASE,CORE=receiver.native,receiver.reference,receiver.BASE,receiver.CORE
from surface.compiler.core_calls import CoreLibrary
from surface.compiler.modules import load
from surface.compiler.shared import emit_shared


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--artifacts',required=True,type=Path)
    p.add_argument('--lake',required=True,type=Path)
    p.add_argument('--core-tools-built-from',required=True)
    p.add_argument('--normal',action='store_true',help='emit the admitted mutation through the actual normal command')
    args=p.parse_args();out=args.artifacts.resolve();out.mkdir(parents=True,exist_ok=False)
    lake=args.lake.absolute();tools=CORE/'.lake/build/bin'
    pin=subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip()
    built=subprocess.check_output(['git','rev-parse',args.core_tools_built_from],cwd=ROOT,text=True).strip()
    assert not subprocess.check_output(['git','diff',built,pin,'--','core'],cwd=ROOT,text=True).strip()
    assert not subprocess.check_output(['git','status','--porcelain','--','core','surface/compiler',
        str(receiver.HERE.relative_to(ROOT))],cwd=ROOT,text=True).strip()
    contract=json.loads((receiver.HERE/'cases.json').read_text())['admitted_mutation_controls']
    policies,_=scopes.corpus()
    data=dict(status='running',source_revision=pin,core_tools_built_from=built,source_dirty=False,
        scope='Two admitted wrong policies, compared with both independent literal expectations. Finite mutation strength, not public admission or native proof.',
        commands=[],runs=[],native_observations=0,reference_observations=0,public_admission=args.normal,
        qualification_route='normal-module-policy-controls-v1' if args.normal else 'internal-module-policy-controls-v1')
    def save():
        path=out/'report.tmp';path.write_text(json.dumps(data,indent=2)+'\n');path.replace(out/'report.json')
    def norm(s):return str(s).replace(str(out),'$RUNS').replace(str(lake),'$LAKE').replace(str(ROOT),'$VIVE_ROOT')
    def run(label,argv,stdin=None,cwd=ROOT,emission=False):
        result=subprocess.run(list(map(str,argv)),input=stdin,cwd=cwd,capture_output=True,text=True,timeout=180,
            env={**os.environ,'ASAN_OPTIONS':'detect_leaks=1','UBSAN_OPTIONS':'halt_on_error=1'})
        data['commands'].append(dict(label=label,argv=[norm(a) for a in argv],exit_code=result.returncode,
            **({'stdout_bytes':len(result.stdout.encode())} if emission else {'stdout':norm(result.stdout)}),
            stderr=norm(result.stderr),**({'stdin':stdin} if stdin else {})));save()
        assert result.returncode==0 and not result.stderr,(label,result.stdout,result.stderr)
        return result.stdout
    def emit(directory,authored,provider):
        interface=json.loads(run(directory.name+'-query',[tools/'declarations',provider]))
        module=directory/'surface';module.mkdir();entry=fixtures.write(module,authored)
        checked=load(entry,CoreLibrary(provider,interface,directory),experimental_module_failure_scopes=not args.normal)
        text,mapping=emit_shared(checked,'run');assert mapping
        path=directory/'emitted.vive'
        if args.normal:
            run(directory.name+'-normal-emit',[ROOT/'surface/vive','emit-core-export',entry,'--entry','run',
                '--core-library',provider,'--core-query','compiled','--lake',lake,'--calls','shared','--output',path])
            assert path.read_text()==text
        else:path.write_text(text)
        run(directory.name+'-admit',[tools/'vive','check',path])
        return path
    def record(intended,authored,kind,mode,rows,actual):
        wrong={c['id']:c for c in policies[authored]}
        expected=[wrong[c['id']]['expected'] if kind=='native' else reference.expected_reference(wrong[c['id']]) for c in rows]
        target=[c['expected'] if kind=='native' else reference.expected_reference(c) for c in rows]
        assert actual==expected and all(a!=b for a,b in zip(actual,target)),(intended,authored,actual,target)
        data['runs'].append(dict(intended=intended,authored=authored,receiver=kind,mode=mode,
            cases=[c['id'] for c in rows],observations=actual,intended_observations=target))
        data[kind+'_observations']+=len(rows);save()
    save()
    try:
        for mutation in contract['policies']:
            intended,authored=mutation['intended'],mutation['authored']
            indexed={c['id']:c for c in policies[intended]};rows=[indexed[n] for n in contract['cases']]
            for kind in ('native','reference'):
                directory=out/(intended+'-as-'+authored+'-'+kind);directory.mkdir()
                provider=directory/'provider.vive'
                if kind=='native':provider.write_text(scopes.moved_imports((BASE/'provider.vive').read_text(),BASE,directory))
                else:
                    worlds={reference.environment(c) for c in rows};assert len(worlds)==1
                    world=worlds.pop();text=(BASE/'scripted.vive.in').read_text()
                    for old,new in {'@CHOICE_IMPORT@':os.path.relpath(native.PEER/'choice.vive',directory),
                        '@FAIL_OPEN@':str(world[0]),'@FAIL_FIRST_OWNER@':str(world[1]),
                        '@FAIL_SECOND_OWNER@':str(world[2]),'@BEHAVIOR@':str(world[3])}.items():text=text.replace(old,new)
                    assert '@' not in text;provider.write_text(text)
                program=emit(directory,authored,provider)
                if kind=='native':
                    c=run(directory.name+'-export',[tools/'nativeC','export',program,'surface_export','vive_observe',
                        '--trust-foreign-module',native.PEER/'handles.vive','--trust-foreign-module',provider],emission=True)
                    (directory/'generated.c').write_text(c)
                    for mode,flags in native.MODES.items():
                        binary=directory/mode;run(directory.name+'-'+mode+'-build',['clang-18','-std=c11',*flags,
                            '-I',CORE/'runtime','-I',native.PEER,'-I',directory,BASE/'host.c',BASE/'provider.c','-o',binary])
                        inputs=''.join(' '.join(map(str,c['input']+[0]))+'\n' for c in rows)
                        actual=[native.decode(line) for line in run(directory.name+'-'+mode+'-run',[binary],stdin=inputs).splitlines()]
                        record(intended,authored,kind,mode,rows,actual)
                else:
                    actual=[reference.decode_reference(line) for line in run(directory.name+'-run',
                        [lake,'env','lean','--run',BASE/'Trace.lean',program,'surface_export'],
                        stdin=''.join(reference.input_row(c)+'\n' for c in rows),cwd=CORE).splitlines()]
                    record(intended,authored,kind,'scripted',rows,actual)
        for kind in ('native','reference'):assert data[kind+'_observations']==contract['expected_'+kind+'_observations']
        data['status']='passed';save();print('PASS: both admitted wrong policies detected, 4 Reference / 12 native observations')
    except BaseException:
        data['status']='failed';save();raise


if __name__=='__main__':main()
