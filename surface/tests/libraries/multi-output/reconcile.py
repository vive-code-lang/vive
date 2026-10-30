#!/usr/bin/env python3
"""Re-admit all retained structured calls and compare original C byte for byte."""
import argparse
import importlib
import json
from pathlib import Path
import subprocess
import sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[3]
sys.path.insert(0,str(ROOT))
evidence=importlib.import_module('surface.tests.libraries.multi-output.evidence')


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--baseline',type=Path,required=True)
    p.add_argument('--mutations',type=Path,required=True)
    p.add_argument('--core-tools-built-from',required=True)
    p.add_argument('--artifacts',type=Path,required=True)
    args=p.parse_args()
    out=args.artifacts.resolve();out.mkdir(parents=True,exist_ok=False)
    pin=subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip()
    built=subprocess.check_output(['git','rev-parse',args.core_tools_built_from],cwd=ROOT,text=True).strip()
    assert not subprocess.check_output(['git','diff',built,pin,'--','core'],cwd=ROOT,text=True).strip()
    assert not subprocess.check_output(['git','status','--porcelain','--','core','surface/compiler',str(HERE.relative_to(ROOT))],cwd=ROOT,text=True).strip()
    data=dict(status='running',route='structured-word-core-reconciliation-v1',source_revision=pin,
        core_tools_built_from=built,source_dirty=False,prior=[],commands=[],admissions=0,exact_c=0,
        declaration_snapshots=0,runtime_reexecuted=False)
    def save():
        temp=out/'report.tmp';temp.write_text(json.dumps(data,indent=2)+'\n');temp.replace(out/'report.json')
    def run(label,argv,placeholder,base):
        actual=subprocess.run(argv,cwd=ROOT,text=True,capture_output=True,timeout=180)
        def norm(s):return str(s).replace(str(base),placeholder).replace(str(ROOT),'$VIVE_ROOT')
        row=dict(label=label,argv=[norm(s) for s in argv],exit_code=actual.returncode,stderr=norm(actual.stderr))
        if label.endswith('-export'):row['stdout_bytes']=len(actual.stdout.encode())
        else:row['stdout']=norm(actual.stdout)
        data['commands'].append(row);save()
        assert actual.returncode==0 and not actual.stderr,(label,actual.stdout,actual.stderr)
        return actual.stdout
    save()
    try:
        reports=ROOT/'docs/research/results/structured-word-calls'
        for kind,filename,base,validate in [('baseline','qualification',args.baseline.resolve(),evidence.validate),
                ('mutations','admitted-mutations',args.mutations.resolve(),evidence.validate_mutations)]:
            prior=evidence.expand(json.loads((reports/(filename+'.json')).read_text()));validate(prior)
            assert not subprocess.check_output(['git','diff',prior['source_revision'],pin,'--','surface/compiler'],cwd=ROOT,text=True).strip()
            data['prior'].append(dict(kind=kind,source=prior['source_revision'],core_tools=prior['core_tools_built_from']))
            placeholder='$'+kind.upper()+'_RUNS'
            for command in prior['commands']:
                argv=command['argv']
                if argv[0] not in ('$VIVE_ROOT/core/.lake/build/bin/vive',
                        '$VIVE_ROOT/core/.lake/build/bin/nativeC','$VIVE_ROOT/core/.lake/build/bin/declarations'):
                    continue
                actual_argv=[v.replace('$RUNS',str(base)).replace('$VIVE_ROOT',str(ROOT)) for v in argv]
                actual=run(kind+'-'+command['label'],actual_argv,placeholder,base)
                if argv[0].endswith('/declarations'):
                    assert json.loads(actual)==json.loads(command['stdout'])
                    data['declaration_snapshots']+=1
                elif argv[0].endswith('/nativeC'):
                    path=Path(actual_argv[2]).with_name('generated.c')
                    original=path.read_bytes()
                    assert len(original)==command['stdout_bytes'] and actual.encode()==original
                    data['commands'][-1]['exact_original_c']=True
                    data['exact_c']+=1
                else:data['admissions']+=1
                save()
        assert data['admissions']==61 and data['exact_c']==61 and data['declaration_snapshots']==2
        data['status']='passed';save()
        print('PASS:61 Core admissions,61 byte-identical C exports,2 identical declarations; no runtime replay')
    except BaseException:
        data['status']='failed';save();raise


if __name__=='__main__':main()
