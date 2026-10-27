#!/usr/bin/env python3
"""Frozen closed-holder facts and actual Surface begin/abort integration."""
import argparse
import copy
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[3]; CORE=ROOT/'core'
sys.path.insert(0,str(ROOT/'surface/tests'))
from interfaces.replay import formals


def check_facts(interface,facts):
    assert [{'name':p['name'],'slots':formals(p)} for p in interface['procedures']]==facts['procedures']
    assert [{key:n.get(key) for key in facts['nominals'][0]} for n in interface['nominals']]==facts['nominals']


def model(case):
    begin='return err' if case['provider']['begin_refused'] else 'set id key\n  pack txn id\n  return ok'
    abort='err' if case['provider']['abort_refused'] else 'ok'
    return f'''import storage
resource Transaction id:word
proc begin_txn in key:word txn?:Transaction ok key txn err key
  locals id:word
  {begin}
end
proc abort_txn in txn:Transaction ok - err -
  locals id:word
  unpack txn id
  drop id
  return {abort}
end
'''


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lake',required=True);parser.add_argument('--cc',default='clang')
    parser.add_argument('--artifacts',type=Path,required=True);parser.add_argument('--report',type=Path,required=True)
    args=parser.parse_args();out=args.artifacts.resolve();out.mkdir(parents=True,exist_ok=False)
    cc=shutil.which(args.cc);lake=Path(shutil.which(args.lake) or args.lake).absolute()
    env={**os.environ,'PATH':str(lake.parent)+os.pathsep+os.environ['PATH']}
    facts=json.loads((HERE/'facts.json').read_text());provider=ROOT/facts['provider']
    cases=json.loads((HERE/'cases.json').read_text())['cases']
    report=dict(status='running',passed=False,freeze_commit='8e1189c',generated_from_surface=True,
                generated_cursor_transitions=False,reference=[],native={},rejections=[],controls=[])
    def save():
        args.report.parent.mkdir(parents=True,exist_ok=True)
        temp=args.report.with_suffix('.tmp');temp.write_text(json.dumps(report,indent=2)+'\n');temp.replace(args.report)
    def run(label,argv,code=0):
        p=subprocess.run(list(map(str,argv)),cwd=CORE,env=env,text=True,capture_output=True,timeout=180)
        (out/(label+'.stdout')).write_text(p.stdout);(out/(label+'.stderr')).write_text(p.stderr)
        if p.returncode!=code:raise RuntimeError(f'{label}: exit{p.returncode}: {p.stderr[-1600:]}')
        return p
    def emit(label,strategy,library=provider,directory=out):
        path=directory/(label+'.vive')
        run(label+'-surface',[ROOT/'surface/vive','emit-core-export',HERE/'transaction.vive','--core-library',library,
            '--lake',lake,'--entry','run','--calls',strategy,'--output',path])
        run(label+'-check',[CORE/'.lake/build/bin/vive','check',path]);return path
    def native(label,path,library,flags):
        c=out/(label+'.c');binary=out/(label+'.bin')
        c.write_text(run(label+'-export',[CORE/'.lake/build/bin/nativeC','export',path,'surface_export','vive_transaction','--trust-foreign-module',library]).stdout)
        run(label+'-cc',[cc,'-std=c11',*flags,'-I',CORE/'runtime',c,HERE/'observer.c','-o',binary]);return binary
    def inputs(case):return [*case['inputs'],int(case['provider']['begin_refused']),int(case['provider']['abort_refused'])]
    save()
    try:
        report.update(git_base=run('git',['git','rev-parse','HEAD']).stdout.strip(),compiler=run('cc',[cc,'--version']).stdout.splitlines()[0])
        interface=json.loads(run('query',[ROOT/'surface/vive','core-api',provider,'--lake',lake]).stdout)
        check_facts(interface,facts);report['interface']=interface
        for mutation,procedure,formal,key,value in [
            ('close-error-loses-holder','close_cursor','held','err',False),
            ('release-error-loses-transaction','release_cursor','txn','err',False),
            ('commit-refusal-consumes','commit_txn','txn','err',False),
        ]:
            altered=copy.deepcopy(interface)
            row=next(p for p in altered['procedures'] if p['name']==procedure)
            next(f for f in row['formals'] if f['name']==formal)[key]=value
            try:check_facts(altered,facts)
            except AssertionError:report['controls'].append(dict(id=mutation,kind='query-data-mutation',detected=True))
            else:raise AssertionError('missed '+mutation)
        for case in json.loads((HERE/'rejections.json').read_text())['cases']:
            path=out/(case['id']+'.surface.vive');path.write_text(case['source'])
            diagnostic=json.loads(run(case['id'],[ROOT/'surface/vive','check',path,'--core-library',provider,'--lake',lake],2).stderr)['diagnostic']
            assert diagnostic['code']==case['diagnostic'] and case['detail'] in diagnostic['message'],diagnostic
            report['rejections'].append(dict(id=case['id'],diagnostic=diagnostic))
        for strategy in ('inline','shared'):
            path=emit(strategy,strategy)
            denied=run(strategy+'-ungranted',[CORE/'.lake/build/bin/nativeC','export',path,'surface_export','vive_transaction'],1)
            assert not denied.stdout and 'requires host trust' in denied.stderr
            report['rejections'].append(dict(id=strategy+'-ungranted',stdout_empty=True))
            for case in cases:
                directory=out/(strategy+'-'+case['id']);directory.mkdir();library=directory/'model.vive';library.write_text(model(case))
                generated=emit(strategy+'-'+case['id'],strategy,library,directory)
                observed=json.loads(run(strategy+'-'+case['id']+'-ref',[lake,'env','lean','--run',ROOT/'surface/tests/results/Reference.lean',generated,'surface_export',','.join(map(str,case['inputs']))]).stdout)
                wanted=dict(inputs=case['inputs'],ok=case['expected']['status']=='returned',words=case['expected']['words'],fault=None)
                assert observed==wanted,(case['id'],observed,wanted)
                report['reference'].append(dict(strategy=strategy,id=case['id'],observed=observed))
            for profile,flags in {'O0':['-O0'],'O2':['-O2'],'sanitized':['-O1','-g','-fsanitize=address,undefined','-fno-omit-frame-pointer']}.items():
                label=strategy+'-'+profile;binary=native(label,path,provider,flags);observations=[]
                for case in cases:
                    observed=json.loads(run(label+'-'+case['id'],[binary,*inputs(case)]).stdout)
                    assert observed==case['expected'],(case['id'],observed,case['expected'])
                    observations.append(dict(id=case['id'],observed=observed))
                report['native'][label]=observations;save()
        # Admitted library-body mutations, isolated from the shared Core tree.
        for name,old,new,code,detail in [
            ('skip-provider-abort','call raw_abort t ?','drop t',3,'unreleased transaction'),
            ('replace-transaction-id','pack txn t','add t t 1\n  pack txn t',4,'wrong transaction identity'),
        ]:
            directory=out/name;directory.mkdir();library=directory/'cursor.vive'
            text=provider.read_text();assert old in text
            library.write_text(text.replace(old,new,1))
            path=emit(name,'inline',library,directory);binary=native(name,path,library,['-O2'])
            observed=run(name+'-observe',[binary,*inputs(cases[0])],code)
            assert detail in observed.stderr
            report['controls'].append(dict(id=name,kind='admitted-native-mutation',detected=True,observer_exit=code))
        report.update(status='passed',passed=True,case_count=len(cases),limitations=[
            'Generated Surface begin/abort only; cursor transitions and owned outcomes are still unsupported.',
            'Query facts describe typed occupancy/privacy, not runtime instance identity or foreign behavior.',
            'Native provider is an instrumented synchronous model, not a database/OS transaction implementation.',
            'Modeled Surface traps only. Core/native faults, cancellation and remote rollback remain outside this gate.'])
        save();print('PASS: six query contracts, five source refusals,18 reference/54 native cases, five controls');return 0
    except Exception as error:
        report.update(status='failed',error=str(error));save();print('FAIL:',error);return 1

if __name__=='__main__':raise SystemExit(main())
