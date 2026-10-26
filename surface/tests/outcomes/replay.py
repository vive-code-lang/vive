#!/usr/bin/env python3
"""Compare tagged ordinary errors and private failure through named Core outputs."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
CORE=ROOT/'core'
INPUTS=[*range(13),2**32-1,2**32,2**64-1]


def expected(n):
    outputs={'tag':1,'payload':7} if n==0 else {'tag':0,'payload':n} if n<=10 else {}
    return {'input':n,'ok':n<=10,'outputs':outputs,'fault':None}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifacts',type=Path,required=True)
    parser.add_argument('--report',type=Path,required=True)
    parser.add_argument('--cc',default=os.environ.get('CC',shutil.which('cc')))
    parser.add_argument('--lake',default=os.environ.get('LAKE',shutil.which('lake')))
    args=parser.parse_args()
    report={'status':'running','passed':False,'source_language':'Core','generated_from_surface':False,'cases':[]}
    args.report.parent.mkdir(parents=True,exist_ok=True)
    def save():
        temp=args.report.with_suffix('.json.tmp');temp.write_text(json.dumps(report,indent=2)+'\n');temp.replace(args.report)
    def run(label,argv,code=0,env=None):
        r=subprocess.run([str(x) for x in argv],cwd=CORE,capture_output=True,text=True,timeout=180,env=env)
        (out/(label+'.stdout')).write_text(r.stdout);(out/(label+'.stderr')).write_text(r.stderr)
        if r.returncode!=code: raise RuntimeError(f'{label}: exit {r.returncode}: {r.stderr[-2000:]}')
        return r.stdout
    save()
    try:
        out=args.artifacts.resolve();out.mkdir(parents=True,exist_ok=False)
        cc=shutil.which(args.cc) if args.cc else None
        lake=shutil.which(args.lake) if args.lake else None
        if not cc or not lake: raise RuntimeError('Pinned Lake and a C compiler are required; missing stages fail')
        env={**os.environ,'PATH':str(Path(lake).parent)+os.pathsep+os.environ.get('PATH','')}
        report.update(git_base=run('git',['git','rev-parse','HEAD']).strip(),
            compiler=run('compiler',[cc,'--version']).splitlines()[0],
            lake=run('lake-version',[lake,'--version'],env=env).strip(),
            source_paths=['surface/tests/outcomes/','core/Vive/Values/Run.lean','core/Vive/Values/Native.lean'])
        source=HERE/'tagged.vive'; native=CORE/'.lake/build/bin/nativeC'
        run('admission',[CORE/'.lake/build/bin/vive','check',source])
        reference=run('reference',[lake,'env','lean','--run',HERE/'Reference.lean',source,*INPUTS],env=env)
        reference_rows=[json.loads(line) for line in reference.splitlines()]
        assert reference_rows==[expected(n) for n in INPUTS]
        c=out/'outcome.c';c.write_text(run('export',[native,'export',source,'outcome','vive_outcome']))
        profiles={'O0':['-O0'],'O2':['-O2'],'sanitized':['-O1','-g','-fsanitize=address,undefined','-fno-omit-frame-pointer']}
        report['profiles']=profiles
        for profile,flags in profiles.items():
            binary=out/profile
            run('compile-'+profile,[cc,'-std=c11',*flags,'-I',CORE/'runtime',c,HERE/'adapter.c','-o',binary])
            for n in INPUTS:
                observed=json.loads(run(profile+'-'+str(n),[binary,n]))
                assert observed==expected(n),(profile,n,observed,expected(n))
                report['cases'].append({'profile':profile,'input':n,'expected':expected(n),'native':observed,
                                        'reference':reference_rows[INPUTS.index(n)]})
            save()
        mutant=out/'wrong-tag.vive';text=source.read_text();assert 'set tag 0' in text
        mutant.write_text(text.replace('set tag 0','set tag 1'))
        run('mutant-admission',[CORE/'.lake/build/bin/vive','check',mutant])
        mutant_c=out/'wrong-tag.c';mutant_c.write_text(run('mutant-export',[native,'export',mutant,'outcome','vive_outcome']))
        binary=out/'wrong-tag'
        run('mutant-build',[cc,'-std=c11','-O2','-I',CORE/'runtime',mutant_c,HERE/'adapter.c','-o',binary])
        observed=json.loads(run('mutant-run',[binary,1]))
        assert observed['outputs']['payload']==1 and observed!=expected(1)
        report['mutation']={'id':'success-tag-changed-to-error','admitted_by_core':True,'detected':True,'observed':observed}
        report.update(status='passed',passed=True,limitations=[
            'Hand-authored Core ABI control, not an implemented Surface Result/resource connector.',
            'Named-output reference execution uses public runHostObserved; word-only CLI is a distinct single-result route.',
            'Private Core err represents the candidate trap transport; no actual Core/native fault is injected.',
            'Caller supplies distinct valid aligned writable pointers; resources and borrowed results are excluded.',
            'No source-token or deployment-size claim; Git base alone does not attest an executable build.'])
        save();print(f'PASS: {len(INPUTS)} named-output reference cases, {len(report["cases"])} native observations and detected tag mutation');return 0
    except Exception as error:
        report.update(status='failed',passed=False,error=str(error));save();print('FAIL:',error);return 1


if __name__=='__main__':
    raise SystemExit(main())
