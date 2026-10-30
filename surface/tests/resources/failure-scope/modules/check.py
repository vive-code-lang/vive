#!/usr/bin/env python3
"""Qualify opt-in module expansion against unchanged independent histories."""
import argparse
from collections import defaultdict
from copy import deepcopy
import importlib
import json
import os
from pathlib import Path
import subprocess
import sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[4]; CORE=ROOT/'core'
sys.path.insert(0,str(ROOT))
from surface.compiler.core_calls import CoreLibrary
from surface.compiler.frontend import Emitter
from surface.compiler.modules import load
from surface.compiler.shared import emit_shared
fixtures=importlib.import_module('surface.tests.resources.failure-scope.modules.fixtures')
scopes=importlib.import_module('surface.tests.resources.failure-scope.check')
native,reference,BASE=scopes.native,scopes.reference,scopes.BASE


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--lake',type=Path,required=True)
    p.add_argument('--core-tools-built-from',required=True)
    p.add_argument('--artifacts',type=Path,required=True)
    p.add_argument('--normal',action='store_true',help='qualify actual normal CLI emission instead of the internal gate')
    args=p.parse_args();out=args.artifacts.resolve();out.mkdir(parents=True,exist_ok=False)
    pin=subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip()
    assert pin==subprocess.check_output(['git','rev-parse',args.core_tools_built_from],cwd=ROOT,text=True).strip()
    assert not subprocess.check_output(['git','status','--porcelain','--','core','surface/compiler',
        'surface/tools',str(HERE.parent.relative_to(ROOT)),str(BASE.relative_to(ROOT))],cwd=ROOT,text=True).strip()
    lake=args.lake.absolute();tools=CORE/'.lake/build/bin'
    policies,_=scopes.corpus()
    frozen=json.loads((HERE/'cases.json').read_text())
    assert {k:len(v) for k,v in policies.items()}==frozen['histories']
    report=dict(status='running',source_revision=pin,core_tools_built_from=pin,source_dirty=False,
        qualification_route='normal-module-failure-scopes-v1' if args.normal else 'internal-module-failure-scopes-v1',
        public_admission=args.normal,
        commands=[],runs=[],surface=[],native_observations=0,reference_observations=0,
        scope='Finite private-module loader/emitter qualification, with actual Core/native paths and scripted Reference leaves. No public module admission, provider equivalence, async cleanup, native proof or token gate.',
        oracle_freezes=dict(original='5372a473',keep='cdf7bb2c',malformed='ca73fe1b',modules='3640551e'))
    def save():
        path=out/'report.tmp';path.write_text(json.dumps(report,indent=2)+'\n');path.replace(out/'report.json')
    def norm(s):return str(s).replace(str(out),'$RUNS').replace(str(lake),'$LAKE').replace(str(ROOT),'$VIVE_ROOT')
    def run(label,argv,stdin=None,cwd=ROOT,expected=0,emission=False):
        try:
            result=subprocess.run(list(map(str,argv)),cwd=cwd,input=stdin,capture_output=True,text=True,timeout=180,
                env={**os.environ,'ASAN_OPTIONS':'detect_leaks=1','UBSAN_OPTIONS':'halt_on_error=1'})
        except subprocess.TimeoutExpired:
            report['commands'].append(dict(label=label,outcome='timeout'));save();raise
        row=dict(label=label,argv=[norm(a) for a in argv],exit_code=result.returncode,stderr=norm(result.stderr))
        row.update(stdout_bytes=len(result.stdout.encode())) if emission else row.update(stdout=norm(result.stdout))
        if stdin is not None:row['stdin']=stdin
        report['commands'].append(row);save()
        assert result.returncode==expected,(label,result.stdout,result.stderr)
        if expected==0:assert not result.stderr,(label,result.stderr)
        return result.stdout if expected==0 else json.loads(result.stderr)
    def query(provider,label):
        run(label+'-provider-check',[tools/'vive','check',provider])
        return json.loads(run(label+'-declarations',[tools/'declarations',provider]))
    def source(directory,policy,strategy,provider,interface):
        if strategy=='core':
            text=(BASE/'control.vive' if policy=='replace' else HERE.parent/'control-keep.vive').read_text()
            path=directory/'manual.vive';path.write_text(text.replace('import provider.vive',
                'import '+os.path.relpath(provider,directory)))
            return path,'observe'
        module_dir=directory/'surface';module_dir.mkdir()
        entry=fixtures.write(module_dir,policy)
        checked=load(entry,CoreLibrary(provider,interface,directory),experimental_module_failure_scopes=not args.normal)
        assert checked.failure_scope_report['ordinary_custody_rechecked']
        assert checked.failure_scope_report['public_admission'] is args.normal
        text,mapping=(Emitter(checked).program_export('run') if strategy=='inline' else emit_shared(checked,'run'))
        assert any(row.get('source')=='worker.vive' for row in mapping)
        path=directory/'emitted.vive'
        if args.normal:
            run(directory.name+'-normal-emit',[ROOT/'surface/vive','emit-core-export',entry,'--entry','run',
                '--core-library',provider,'--core-query','compiled','--lake',lake,'--calls',strategy,'--output',path])
            assert path.read_text()==text, 'normal command differs from the checked emitter'
        else:path.write_text(text)
        report['surface'].append(dict(path=norm(entry),policy=policy,strategy=strategy,
            source_files=checked.module_graph.source_files(),api=checked.api('run'),
            report=checked.failure_scope_report,mappings=mapping));save()
        return path,'surface_export'

    save()
    try:
        run('clang-version',['clang-18','--version'])
        run('lean-version',[lake,'env','lean','--version'],cwd=CORE)
        providers={}
        for variant in ('original',scopes.BAD):
            directory=out/'providers'/variant;directory.mkdir(parents=True)
            provider=directory/'provider.vive'
            text=scopes.moved_imports((BASE/'provider.vive').read_text(),BASE,directory)
            provider.write_text(scopes.bad_finalizer(text) if variant==scopes.BAD else text)
            providers[variant]=(provider,query(provider,variant))
        for policy,cases in policies.items():
            probe_dir=out/('public-'+policy);probe_dir.mkdir();entry=fixtures.write(probe_dir,policy)
            for command in ('check','api'):
                reply=run('public-'+policy+'-'+command,[ROOT/'surface/vive',command,entry,
                    '--core-library',providers['original'][0],'--core-query','compiled','--lake',lake],expected=0 if args.normal else 2)
                if args.normal:
                    reply=json.loads(reply)
                    if command=='check':assert reply['status']=='checked' and reply['core_admission']=='not-run'
                    else:assert set(reply['functions'])=={'run','mirrored'}
                else:assert reply['diagnostic']['code']=='S_SCOPE'
            for strategy in ('inline','shared','core'):
                subject=policy+'-'+strategy
                groups=defaultdict(list)
                for case in cases:groups[scopes.BAD if case.get('provider_variant')==scopes.BAD else 'original'].append(case)
                for variant,rows in groups.items():
                    directory=out/'native'/(subject+'-'+variant);directory.mkdir(parents=True)
                    provider,interface=providers[variant]
                    program,entry=source(directory,policy,strategy,provider,interface)
                    run(subject+'-'+variant+'-admit',[tools/'vive','check',program])
                    c=run(subject+'-'+variant+'-export',[tools/'nativeC','export',program,entry,'vive_observe',
                        '--trust-foreign-module',native.PEER/'handles.vive','--trust-foreign-module',provider],emission=True)
                    (directory/'generated.c').write_text(c)
                    inputs=''.join(' '.join(map(str,case['input']+[0 if variant==scopes.BAD else
                        native.VARIANTS[case.get('provider_variant','original')]]))+'\n' for case in rows)
                    for mode,flags in native.MODES.items():
                        binary=directory/mode
                        run(subject+'-'+variant+'-'+mode+'-build',['clang-18','-std=c11',*flags,
                            '-I',CORE/'runtime','-I',native.PEER,'-I',directory,BASE/'host.c',BASE/'provider.c','-o',binary])
                        actual=[native.decode(line) for line in run(subject+'-'+variant+'-'+mode+'-run',[binary],stdin=inputs).splitlines()]
                        assert actual==[case['expected'] for case in rows],(subject,variant,mode,actual)
                        report['runs'].append(dict(receiver='native',policy=policy,strategy=strategy,provider=variant,
                            mode=mode,cases=[case['id'] for case in rows],observations=actual))
                        report['native_observations']+=len(actual);save()
                groups=defaultdict(list)
                for case in cases:
                    model=deepcopy(case);bad=case.get('provider_variant')==scopes.BAD
                    if bad:model['provider_variant']='original'
                    groups[(reference.environment(model),bad)].append(case)
                for (world,bad),rows in groups.items():
                    key='-'.join(map(str,world))+('-bad-error' if bad else '')
                    directory=out/'reference'/(subject+'-'+key);directory.mkdir(parents=True)
                    text=(BASE/'scripted.vive.in').read_text()
                    for old,new in {'@CHOICE_IMPORT@':os.path.relpath(native.PEER/'choice.vive',directory),
                        '@FAIL_OPEN@':str(world[0]),'@FAIL_FIRST_OWNER@':str(world[1]),
                        '@FAIL_SECOND_OWNER@':str(world[2]),'@BEHAVIOR@':str(world[3])}.items():text=text.replace(old,new)
                    assert '@' not in text
                    provider=directory/'provider.vive';provider.write_text(scopes.bad_finalizer(text) if bad else text)
                    program,entry=source(directory,policy,strategy,provider,query(provider,subject+'-'+key))
                    run(subject+'-'+key+'-admit',[tools/'vive','check',program])
                    actual=[reference.decode_reference(line) for line in run(subject+'-'+key+'-reference',
                        [lake,'env','lean','--run',BASE/'Trace.lean',program,entry],
                        stdin=''.join(reference.input_row(case)+'\n' for case in rows),cwd=CORE).splitlines()]
                    assert actual==[reference.expected_reference(case) for case in rows],(subject,key,actual)
                    report['runs'].append(dict(receiver='reference',policy=policy,strategy=strategy,environment=key,
                        cases=[case['id'] for case in rows],observations=actual))
                    report['reference_observations']+=len(actual);save()
        assert report['native_observations']==frozen['expected_native_observations']
        assert report['reference_observations']==frozen['expected_reference_observations']
        report['status']='passed';save()
        print('PASS:',report['reference_observations'],'Reference /',report['native_observations'],'native observations')
    except BaseException:
        report['status']='failed';save();raise


if __name__=='__main__':main()
