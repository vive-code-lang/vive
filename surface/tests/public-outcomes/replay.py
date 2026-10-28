#!/usr/bin/env python3
"""Replay frozen public-outcome boundaries through real Core and native tools."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[3]
CORE = ROOT/'core'
sys.path[:0] = [str(ROOT), str(ROOT/'surface/tests')]
from surface.tests.public_outcome_fixtures import CORPUS, HERE, fixture, promoted, refused, wanted
from propagation.transport import caller


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('lake', 'cc', 'core-tools-built-from'):
        parser.add_argument('--'+name, required=True)
    for name in ('artifacts', 'report'):
        parser.add_argument('--'+name, type=Path, required=True)
    args = parser.parse_args()
    out = args.artifacts.resolve(); out.mkdir(parents=True, exist_ok=False)
    lake = Path(shutil.which(args.lake) or args.lake).absolute()
    cc = shutil.which(args.cc)
    if cc is None: raise RuntimeError('Native compiler required; no skipped pass')
    env = {**os.environ, 'PATH':str(lake.parent)+os.pathsep+os.environ['PATH']}
    report = dict(status='running', freeze='7ab539a4', diagnostic_correction='34ccf770',
        core_tools_built_from=args.core_tools_built_from, runs=[], promotions=[],
        refusals=[], standalone=[], controls=[], commands=[])

    def save():
        args.report.parent.mkdir(parents=True, exist_ok=True)
        temporary = args.report.with_suffix('.tmp')
        temporary.write_text(json.dumps(report,indent=2)+'\n'); temporary.replace(args.report)

    def run(label, argv, code=0):
        result = subprocess.run(list(map(str,argv)), cwd=CORE, env=env,
            text=True, capture_output=True, timeout=180)
        (out/(label+'.stdout')).write_text(result.stdout)
        (out/(label+'.stderr')).write_text(result.stderr)
        report['commands'].append(dict(label=label, argv=list(map(str,argv)), exit_code=result.returncode,
            stdout_bytes=len(result.stdout.encode()), stderr_bytes=len(result.stderr.encode())))
        if result.returncode != code:
            raise RuntimeError(label+': '+str(result.returncode)+': '+result.stderr[-2000:])
        return result

    def state():
        assert subprocess.run(['git','diff','--quiet','HEAD','--'],cwd=ROOT).returncode == 0
        return {key:subprocess.check_output(['git','rev-parse',ref],cwd=ROOT,text=True).strip()
                for key,ref in (('commit','HEAD'),('tree','HEAD^{tree}'))}

    def emit(label, source, entry, strategy):
        path = out/(label+'.vive')
        run(label+'-emit',[ROOT/'surface/vive','emit-core-export',source,'--entry',entry,
                          '--calls',strategy,'--output',path])
        run(label+'-admit',[CORE/'.lake/build/bin/vive','check',path])
        return path

    def reference(label, path, cases):
        inputs = [','.join(map(str,c['inputs'])) for c in cases]
        result = run(label,[lake,'env','lean','--run',ROOT/'surface/tests/results/Reference.lean',
                           path,'surface_export',*inputs])
        return [json.loads(line) for line in result.stdout.splitlines()]

    def native(label, path, dimensions, flags, cases, sanitized=False):
        source, adapter, binary = out/(label+'.c'), out/(label+'-caller.c'), out/(label+'.bin')
        source.write_text(run(label+'-export',[CORE/'.lake/build/bin/nativeC','export',
                                              path,'surface_export','vive_outcome']).stdout)
        adapter.write_text(caller(*dimensions))
        run(label+'-cc',[cc,'-std=c11',*flags,'-I',CORE/'runtime',source,adapter,'-o',binary])
        result = run(label,[binary,*[','.join(map(str,c['inputs'])) for c in cases]])
        if sanitized and result.stderr:
            raise RuntimeError('Sanitizer stderr is not empty: '+label)
        return [json.loads(line) for line in result.stdout.splitlines()]

    def qualify(label, path, dimensions, cases):
        expected = [wanted(case) for case in cases]
        observed = reference(label+'-reference',path,cases)
        assert observed==expected,(label,'reference',observed,expected)
        row = dict(id=label, dimensions=dimensions, case_ids=[case['id'] for case in cases],
                   reference=observed, native={})
        for profile,flags in {'O0':['-O0'],'O2':['-O2'],
                'sanitized':['-O1','-g','-fsanitize=address,undefined','-fno-omit-frame-pointer']}.items():
            observed = native(label+'-'+profile,path,dimensions,flags,cases,profile=='sanitized')
            assert observed==expected,(label,profile,observed,expected)
            row['native'][profile]=observed
        return row

    def mutation(label, path, dimensions, case, wrong_words):
        run(label+'-admit',[CORE/'.lake/build/bin/vive','check',path])
        observed = reference(label+'-reference',path,[case])[0]
        actual = native(label+'-native',path,dimensions,['-O2'],[case])[0]
        wrong = dict(inputs=case['inputs'],ok=True,words=wrong_words,fault=None)
        assert observed==actual==wrong and actual!=wanted(case),(label,observed,actual)
        report['controls'].append(dict(id=label,case=case['id'],admitted=True,
            reference=observed,native=actual,expected=wanted(case),detected=True))

    save()
    try:
        report['source_state_start']=state()
        run('core-source-identity',['git','diff','--exit-code',args.core_tools_built_from,'--','.'])
        report['compiler']=run('cc-version',[cc,'--version']).stdout.splitlines()[0]
        source = fixture(out/'source')
        report['apis']={entry:json.loads(run('api-'+entry,[ROOT/'surface/vive','api',source,
                            '--entry',entry]).stdout) for entry in CORPUS['dimensions']}
        for case in json.loads((HERE/'rejections.json').read_text())['cases']:
            path=refused(out/case['id'],case)
            result=run(case['id'],[ROOT/'surface/vive','check',path],2)
            diagnostic=json.loads(result.stderr)['diagnostic']
            assert not result.stdout and diagnostic['code']==case['diagnostic']
            assert diagnostic.get('source')==case['origin']
            report['refusals'].append(dict(id=case['id'],diagnostic=diagnostic))
        for command in ('run','build','emit-core'):
            target=out/('unsupported-'+command)
            result=run('standalone-'+command,[ROOT/'surface/vive',command,source,'--entry','read',
                                              '--inputs','[]','--output',target],2)
            diagnostic=json.loads(result.stderr)['diagnostic']
            assert not result.stdout and not target.exists() and diagnostic['code']=='S_UNSUPPORTED'
            report['standalone'].append(dict(command=command,diagnostic=diagnostic))
        for strategy in ('inline','shared'):
            for entry,dimensions in CORPUS['dimensions'].items():
                label=strategy+'-'+entry; cases=[c for c in CORPUS['cases'] if c['entry']==entry]
                path=emit(label,source,entry,strategy)
                report['runs'].append(qualify(label,path,dimensions,cases)); save()
                print(label,'passed',len(cases),'Reference +',len(cases)*3,'native',flush=True)
            for index,case in enumerate(json.loads((HERE/'promotions.json').read_text())['cases']):
                label=strategy+'-promotion-'+str(index)
                entry=promoted(out/label,case)
                cases=[dict(id=str(n),inputs=inputs,expected=dict(status='trap' if words is None else 'returned',
                    words=[] if words is None else words)) for n,(inputs,words) in enumerate(case['observations'])]
                path=emit(label,entry,'run',strategy)
                row=qualify(label,path,[case['arity'],case['width']],cases)
                report['promotions'].append(dict(row,original=case)); save()

            original=(out/(strategy+'-constant.vive')).read_text()
            changed,n=re.subn(r'(?m)^(  le \w+ )3( else \w+)$',r'\g<1>18446744073709551615\2',original,count=1)
            assert n==1
            label=strategy+'-missing-tag-guard'; path=out/(label+'.vive'); path.write_text(changed)
            case=next(c for c in CORPUS['cases'] if c['id']=='constant-unused-bad-tag')
            mutation(label,path,[4,1],case,[7])

            original=(out/(strategy+'-identity.vive')).read_text()
            changed,n=re.subn(r'(?m)^  eq (\w+) 0 else (\w+)$',
                r'  le \1 18446744073709551615 else \2',original,count=1)
            assert n==1
            label=strategy+'-missing-padding-guard'; path=out/(label+'.vive'); path.write_text(changed)
            case=next(c for c in CORPUS['cases'] if c['id']=='identity-empty-pad-one')
            mutation(label,path,[4,4],case,[0,1,0,0])

            label=strategy+'-swapped-outcomes'; entry=fixture(out/label)
            text=entry.read_text(); old='if flag { return left; }\n    return right;'; assert text.count(old)==1
            entry.write_text(text.replace(old,'if flag { return right; }\n    return left;'))
            path=emit(label,entry,'pick',strategy)
            case=next(c for c in CORPUS['cases'] if c['id']=='pick-left-same-contract')
            mutation(label,path,[5,2],case,[1,3]); save()
        report['source_state_end']=state()
        assert report['source_state_start']==report['source_state_end']
        report['reference_count']=sum(len(row['reference']) for row in report['runs']+report['promotions'])
        report['native_count']=sum(sum(len(rows) for rows in row['native'].values())
                                  for row in report['runs']+report['promotions'])
        report['status']='passed'
    except Exception as error:
        report['status']='failed'; report['error']=str(error); raise
    finally:
        save()


if __name__=='__main__': main()
