#!/usr/bin/env python3
"""Re-admit and replay public outcomes while comparing qualified Core/C artifacts."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

ROOT=Path(__file__).resolve().parents[3]
CORE=ROOT/'core'
sys.path[:0]=[str(ROOT),str(ROOT/'surface/tests')]
from surface.tests.public_outcome_fixtures import CORPUS, HERE, fixture, promoted, wanted


def groups(directory):
    source=fixture(directory/'source')
    promotions=json.loads((HERE/'promotions.json').read_text())['cases']
    for strategy in ('inline','shared'):
        for entry in CORPUS['dimensions']:
            yield strategy+'-'+entry,source,entry,strategy,[c for c in CORPUS['cases'] if c['entry']==entry]
        for index,case in enumerate(promotions):
            label=strategy+'-promotion-'+str(index)
            rows=[dict(id=str(n),inputs=inputs,expected=dict(status='trap' if words is None else 'returned',
                  words=[] if words is None else words)) for n,(inputs,words) in enumerate(case['observations'])]
            yield label,promoted(directory/label,case),'run',strategy,rows


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ('prior-report','prior-artifacts','artifacts','report'):parser.add_argument('--'+name,type=Path,required=True)
    for name in ('lake','core-tools-built-from'):parser.add_argument('--'+name,required=True)
    args=parser.parse_args();out=args.artifacts.resolve();out.mkdir(parents=True,exist_ok=False)
    old=args.prior_artifacts.resolve();prior=json.loads(args.prior_report.read_text())
    assert prior['status']=='passed' and prior['reference_count']==182
    old_rows={row['id']:row for row in prior['runs']+prior['promotions']}
    assert len(old_rows)==28
    lake=Path(shutil.which(args.lake) or args.lake).absolute()
    env={**os.environ,'PATH':str(lake.parent)+os.pathsep+os.environ['PATH']}
    report=dict(status='running',core_tools=args.core_tools_built_from,
        comparison_source=prior['source_state_start']['commit'],comparison_core_tools=prior['core_tools_built_from'],
        runs=[],commands=[],limitations=[
            'Reference replay and byte comparisons only; no new native execution or timing claim.',
            'Earlier native observations retain their original source/tool pins.',
            'Compared artifacts are supplied by the runner; this does not attest their custody.'])
    def save():
        args.report.parent.mkdir(parents=True,exist_ok=True)
        temporary=args.report.with_suffix('.tmp');temporary.write_text(json.dumps(report,indent=2)+'\n');temporary.replace(args.report)
    def state():
        assert subprocess.run(['git','diff','--quiet','HEAD','--'],cwd=ROOT).returncode==0
        return {k:subprocess.check_output(['git','rev-parse',v],cwd=ROOT,text=True).strip()
                for k,v in [('commit','HEAD'),('tree','HEAD^{tree}') ]}
    def run(label,argv):
        argv=list(map(str,argv));result=subprocess.run(argv,cwd=CORE,env=env,text=True,capture_output=True,timeout=180)
        (out/(label+'.stdout')).write_text(result.stdout);(out/(label+'.stderr')).write_text(result.stderr)
        normalized=[x.replace(str(lake),'$LAKE').replace(str(out),'$ARTIFACTS').replace(str(old),'$PRIOR_ARTIFACTS').replace(str(ROOT),'$VIVE_ROOT') for x in argv]
        report['commands'].append(dict(label=label,argv=normalized,exit_code=result.returncode,stderr_bytes=len(result.stderr.encode())))
        if result.returncode:raise RuntimeError(label+': '+result.stderr[-1500:])
        return result.stdout
    save()
    try:
        report['source_state_start']=state()
        subprocess.run(['git','diff','--exit-code',args.core_tools_built_from,'--','.'],cwd=CORE,check=True,capture_output=True)
        seen=set()
        for label,source,entry,strategy,cases in groups(out):
            prior_row=old_rows[label];seen.add(label);ids=[case['id'] for case in cases];expected=[wanted(case) for case in cases]
            assert prior_row['case_ids']==ids and prior_row['reference']==expected
            path=out/(label+'.vive')
            run(label+'-emit',[ROOT/'surface/vive','emit-core-export',source,'--entry',entry,'--calls',strategy,'--output',path])
            assert path.read_bytes()==(old/(label+'.vive')).read_bytes(),('Core differs',label)
            run(label+'-admit',[CORE/'.lake/build/bin/vive','check',path])
            c=run(label+'-export',[CORE/'.lake/build/bin/nativeC','export',path,'surface_export','vive_outcome'])
            assert c==(old/(label+'-O2.c')).read_text(),('C differs',label)
            (out/(label+'.c')).write_text(c)
            actual=[json.loads(line) for line in run(label+'-reference',[lake,'env','lean','--run',
                ROOT/'surface/tests/results/Reference.lean',path,'surface_export',
                *[','.join(map(str,case['inputs'])) for case in cases]]).splitlines()]
            assert actual==expected,('Reference differs',label)
            report['runs'].append(dict(id=label,core_identical=True,c_identical=True,case_ids=ids,reference=actual));save()
        assert seen==set(old_rows)
        report['reference_count']=sum(len(row['reference']) for row in report['runs']);assert report['reference_count']==182
        report['source_state_end']=state();assert report['source_state_start']==report['source_state_end']
        report['status']='passed'
    except Exception as error:report.update(status='failed',error=str(error));raise
    finally:save()


if __name__=='__main__':main()
