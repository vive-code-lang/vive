#!/usr/bin/env python3
"""Qualify the hand-Core settlement client without changing earlier receivers."""
import argparse
import json
from pathlib import Path
import shutil
import subprocess

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[3]
CORE=ROOT/'core'


def main():
    if not __debug__:
        raise SystemExit('qualification requires assertions')
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifacts',type=Path,required=True)
    parser.add_argument('--lake',type=Path,required=True)
    parser.add_argument('--core-tools-built-from',required=True)
    args=parser.parse_args()
    out=args.artifacts.resolve(); out.mkdir(parents=True,exist_ok=False)
    lake=args.lake.absolute()
    tools=subprocess.check_output(['git','rev-parse',args.core_tools_built_from],cwd=ROOT,text=True).strip()
    subprocess.run(['git','diff','--exit-code',tools,'--','core'],cwd=ROOT,check=True,capture_output=True)
    status=['git','status','--porcelain','--','surface/tests/operations/settlement','surface/tests/results/Reference.lean','core']
    report=dict(status='running',source_kind='hand-Core settlement; no Surface nested-call admission',
        source_revision=subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip(),
        core_tools_built_from=tools,working_changes=subprocess.check_output(status,cwd=ROOT,text=True).splitlines(),
        commands=[],observations={})
    cases=json.loads((HERE/'cases.json').read_text())

    def save():
        temp=out/'report.tmp'; temp.write_text(json.dumps(report,indent=2)+'\n'); temp.replace(out/'report.json')

    def run(label,argv,export=False):
        result=subprocess.run(list(map(str,argv)),cwd=CORE,text=True,capture_output=True,timeout=180)
        (out/(label+'.stdout')).write_text(result.stdout); (out/(label+'.stderr')).write_text(result.stderr)
        norm=lambda s:s.replace(str(out),'$RUNS').replace(str(lake),'$LAKE').replace(str(ROOT),'$VIVE_ROOT')
        row=dict(label=label,argv=[norm(str(s)) for s in argv],exit_code=result.returncode,
                 stdout=norm(result.stdout),stderr=norm(result.stderr))
        if export: row.update(stdout='Generated C remains outside Git.',stdout_bytes=len(result.stdout.encode()))
        report['commands'].append(row); save()
        assert result.returncode==0 and not result.stderr,(label,result.stderr)
        return result.stdout

    save()
    try:
        cc=shutil.which('clang'); assert cc,'Clang required; no skipped native stage'
        run('clang-version',[cc,'--version'])
        provider=(CORE/'bench/resource/owned-read/protocol.vive').read_text()
        client=(HERE/'direct.vive').read_text()
        start=provider.index('proc late_ack in'); end=provider.index('\nend',start)
        body=provider[start:end]; guard='  call matches p n else wrong\n'; assert body.count(guard)==1
        stale_provider=provider[:start]+body.replace(guard,'')+provider[end:]
        assert client.count('  set reused 1')==1
        variants={'baseline':(provider,client),
            'claim-retired-after-reuse':(provider,client.replace('  set reused 1','  set reused 0')),
            'accept-stale-ack':(stale_provider,client)}
        profiles={'clang_O0':['-O0'],'clang_O2':['-O2'],
            'sanitized':['-O1','-g','-fsanitize=address,undefined','-fno-sanitize-recover=all','-fno-omit-frame-pointer']}
        for label,(library,source) in variants.items():
            directory=out/label; directory.mkdir()
            path=directory/'protocol.vive'; path.write_text(library+'\n'+(HERE/'driver.vive.inc').read_text())
            (directory/'client.vive').write_text(source+'\n'+(HERE/'forward.vive.inc').read_text())
            run(label+'-check',[CORE/'.lake/build/bin/vive','check',path])
            raw=run(label+'-reference',[lake,'env','lean','--run',ROOT/'surface/tests/results/Reference.lean',
                path,'fixture_observe',*[f"{c['generation']},{c['stale']}" for c in cases['cases']]])
            observations=[json.loads(line) for line in raw.splitlines()]
            assert len(observations)==len(cases['cases'])
            different=[]
            for case,actual in zip(cases['cases'],observations,strict=True):
                assert actual['ok'] and actual['fault'] is None
                assert actual['inputs']==[case['generation'],case['stale']]
                if actual['words']!=case['words']: different.append(case['id'])
            assert different==([] if label=='baseline' else cases['admitted_policy_mutants'][label]),(label,different)
            report['observations'][label+'-reference']=observations
            (directory/'generated.c').write_text(run(label+'-export',[CORE/'.lake/build/bin/nativeC',
                'export',path,'fixture_observe','vive_settle_observe'],export=True))
            for profile in profiles if label=='baseline' else ('clang_O2',):
                binary=directory/(profile+'.bin')
                run(label+'-'+profile+'-cc',[cc,'-std=c11',*profiles[profile],'-I',CORE/'runtime',
                    '-I',directory,HERE/'observer.c','-o',binary])
                rows=[]; different=[]
                for denied in (0,1) if label=='baseline' else (0,):
                    for case in cases['cases']:
                        actual=json.loads(run(label+'-'+profile+'-'+case['id']+'-'+str(denied),
                            [binary,case['generation'],case['stale'],denied]))
                        expected=cases['allocation_denied'] if denied else dict(ok=True,words=case['words'],**cases['allocation_allowed'])
                        if label=='baseline': assert actual==expected,(case['id'],profile,denied,actual)
                        else:
                            assert {k:v for k,v in actual.items() if k!='words'}=={k:v for k,v in expected.items() if k!='words'}
                            if actual['words']!=case['words']: different.append(case['id'])
                        rows.append(dict(case=case['id'],denied=denied,observed=actual))
                if label!='baseline': assert different==cases['admitted_policy_mutants'][label]
                report['observations'][label+'-'+profile]=rows; save()
        assert report['working_changes']==subprocess.check_output(status,cwd=ROOT,text=True).splitlines()
        report.update(status='passed',reference_observations=6,native_observations=36,
            mutant_reference_observations=12,mutant_native_observations=12,
            limits=cases['limits'])
        save(); print('PASS: hand-Core settlement; 6 Reference/36 native and two policy mutants (12/12)')
    except BaseException:
        report['status']='failed'; save(); raise


if __name__=='__main__': main()
