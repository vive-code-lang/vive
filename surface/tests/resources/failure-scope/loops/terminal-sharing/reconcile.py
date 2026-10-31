#!/usr/bin/env python3
"""Re-admit qualified terminal fixtures and compare declarations/C after Core changes."""
import argparse
import importlib
import json
from pathlib import Path
import subprocess
import sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[5]
sys.path.insert(0,str(ROOT))
evidence=importlib.import_module('surface.tests.resources.failure-scope.loops.evidence')
NAMES=['explicit','original','original-narrow','original-shadow','original-nested',
    'shared','malformed','wrong-break','shared-narrow','shared-shadow','shared-nested']


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--prior-artifacts',type=Path,required=True)
    parser.add_argument('--artifacts',type=Path,required=True)
    parser.add_argument('--core-tools-built-from',required=True)
    parser.add_argument('--lake',type=Path,required=True)
    args=parser.parse_args();old=args.prior_artifacts.resolve();out=args.artifacts.resolve();out.mkdir(parents=True,exist_ok=False)
    pin=subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip()
    built=subprocess.check_output(['git','rev-parse',args.core_tools_built_from],cwd=ROOT,text=True).strip()
    assert not subprocess.check_output(['git','diff',built,pin,'--','core'],cwd=ROOT,text=True).strip()
    assert not subprocess.check_output(['git','status','--porcelain','--','core','surface/compiler','surface/tools',str(HERE.relative_to(ROOT))],cwd=ROOT,text=True).strip()
    data=dict(status='running',route='terminal-core-reconciliation-v1',source_revision=pin,core_tools_built_from=built,
        source_dirty=False,runtime_reexecuted=False,prior=[],commands=[],stdout_pool=[],admissions=0,exact_c=0,declarations=0,normal_refusals=0,
        scope='Fresh Core checks, declaration snapshots and exact retained C; original execution/size evidence keeps its old pins.')
    def norm(s):return str(s).replace(str(old),'$PRIOR').replace(str(out),'$RUNS').replace(str(args.lake.absolute()),'$LAKE').replace(str(ROOT),'$VIVE_ROOT')
    def save():
        temporary=out/'report.tmp';temporary.write_text(json.dumps(data,indent=2)+'\n');temporary.replace(out/'report.json')
    def run(label,argv,expected=0,query=False):
        result=subprocess.run(argv,cwd=ROOT,capture_output=True,text=True,timeout=180)
        row=dict(label=label,argv=[norm(v) for v in argv],exit_code=result.returncode,stderr=norm(result.stderr))
        if query:
            text=norm(result.stdout)
            if text not in data['stdout_pool']:data['stdout_pool'].append(text)
            row['stdout_receipt']=data['stdout_pool'].index(text)
        else:row['stdout_bytes']=len(result.stdout.encode())
        data['commands'].append(row);save()
        assert result.returncode==expected,(label,result.stdout,result.stderr)
        assert not result.stderr if expected==0 else not result.stdout and result.stderr
        return result
    save()
    try:
        for name in NAMES:
            directory=old/name;prior=evidence.expand(json.loads((directory/'report.json').read_text()));evidence.validate(prior)
            assert not subprocess.check_output(['git','diff',prior['source_revision'],pin,'--','surface/compiler','surface/tools'],cwd=ROOT,text=True).strip()
            data['prior'].append(dict(name=name,source=prior['source_revision'],core_tools=prior['core_tools_built_from']))
            for command in prior['commands']:
                label=command['label'];kind=('refusal' if label.startswith('normal-closed-') else 'admit' if label.endswith('-check')
                    else 'declaration' if label.endswith('-declarations') else 'export' if label.endswith('-export') else None)
                if kind is None:continue
                argv=[v.replace('$RUNS',str(directory)).replace('$LAKE',str(args.lake.absolute())).replace('$VIVE_ROOT',str(ROOT)) for v in command['argv']]
                actual=run(name+'-'+label,argv,expected=2 if kind=='refusal' else 0,query=kind=='declaration')
                if kind=='admit':data['admissions']+=1
                elif kind=='refusal':
                    before=json.loads(command['stderr'])['diagnostic'];after=json.loads(actual.stderr)['diagnostic']
                    assert {k:v for k,v in before.items() if k!='message'}=={k:v for k,v in after.items() if k!='message'}
                    assert after['code']=='S_SCOPE' and 'loops' in after['message'];data['normal_refusals']+=1
                elif kind=='declaration':
                    normalized=actual.stdout.replace(str(directory),'$RUNS').replace(str(args.lake.absolute()),'$LAKE').replace(str(ROOT),'$VIVE_ROOT')
                    assert json.loads(normalized)==json.loads(command['stdout']);data['declarations']+=1
                else:
                    assert actual.stdout.encode()==(Path(argv[2]).parent/'generated.c').read_bytes()
                    assert len(actual.stdout.encode())==command['stdout_bytes'];data['exact_c']+=1
            save()
        assert (data['admissions'],data['declarations'],data['exact_c'],data['normal_refusals'])==(356,268,56,22)
        data['status']='passed';save();print('PASS:356 Core admissions,268 exact declarations,56 exact C exports,22 normal refusals; no runtime/size replay')
    except BaseException:
        data['status']='failed';save();raise


if __name__=='__main__':main()
