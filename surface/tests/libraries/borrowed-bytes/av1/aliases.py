#!/usr/bin/env python3
"""Check native Source value/host refusal separation with original qualified C."""
import argparse
import importlib
import json
import os
from pathlib import Path
import subprocess
import sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[4]
sys.path.insert(0,str(ROOT))
evidence=importlib.import_module('surface.tests.libraries.borrowed-bytes.av1.source_evidence')
MODES=importlib.import_module('surface.tests.libraries.borrowed-bytes.av1.baseline').MODES
CONTROLS=['header-only-success','null-empty-Source-Err','aliased-results','result-overlaps-input',
          'null-result','overflowing-input-range','null-nonempty-input']


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--qualification-artifacts',type=Path,required=True)
    p.add_argument('--artifacts',type=Path,required=True)
    args=p.parse_args()
    out=args.artifacts.resolve();out.mkdir(parents=True,exist_ok=False)
    prior_path=args.qualification_artifacts.resolve()
    prior=json.loads((prior_path/'report.json').read_text());evidence.validate(prior)
    pin=subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip()
    assert not subprocess.check_output(['git','diff',prior['source_revision'],pin,'--','core','surface/compiler',
        str((HERE/'header.vive').relative_to(ROOT)),str((HERE/'program.vive').relative_to(ROOT))],cwd=ROOT,text=True).strip()
    assert not subprocess.check_output(['git','status','--porcelain','--','core','surface/compiler',str(HERE.relative_to(ROOT))],cwd=ROOT,text=True).strip()
    data=dict(status='running',route='surface-byte-host-publication-v1',source_revision=pin, storage_compiler_revision=prior.get('storage_compiler_revision', prior['source_revision']),
        core_tools_built_from=prior['core_tools_built_from'],source_dirty=False,normal_admission=False,
        qualified_source=prior['source_revision'],controls=CONTROLS,commands=[],runs=[],native_observations=0)
    def save():
        temp=out/'report.tmp';temp.write_text(json.dumps(data,indent=2)+'\n');temp.replace(out/'report.json')
    def norm(s):return str(s).replace(str(prior_path),'$QUALIFIED').replace(str(out),'$RUNS').replace(str(ROOT),'$VIVE_ROOT')
    def run(label,argv,emission=False):
        actual=subprocess.run(list(map(str,argv)),cwd=ROOT,text=True,capture_output=True,timeout=180,
            env={**os.environ,'ASAN_OPTIONS':'detect_leaks=1','UBSAN_OPTIONS':'halt_on_error=1'})
        row=dict(label=label,argv=[norm(s) for s in argv],exit_code=actual.returncode,stderr=norm(actual.stderr))
        row.update(stdout_bytes=len(actual.stdout.encode())) if emission else row.update(stdout=norm(actual.stdout))
        data['commands'].append(row);save()
        assert actual.returncode==0 and not actual.stderr,(label,actual.stdout,actual.stderr)
        return actual.stdout
    save()
    try:
        for storage in ('ordinary','temporary','lazy'):
            for strategy in ('inline','shared'):
                label=storage+'-'+strategy+'-header';directory=prior_path/label
                emitted=run(label+'-export',[ROOT/'core/.lake/build/bin/nativeC','export',directory/'program.vive',
                    'surface_export','vive_source'],True)
                assert emitted.encode()==(directory/'generated.c').read_bytes()
                data['commands'][-1]['exact_qualified_c']=True
                for mode,flags in MODES.items():
                    binary=out/(label+'-'+mode)
                    run(label+'-'+mode+'-build',['clang-18','-std=c11',*flags,'-I',ROOT/'core/runtime',
                        directory/'generated.c',HERE/'aliases.c','-o',binary])
                    assert run(label+'-'+mode,[binary])=='7\n'
                    data['runs'].append(dict(subject=label,mode=mode,controls=7,passed=True))
                    data['native_observations']+=7
        assert data['native_observations']==126
        data['status']='passed';save();print('PASS:126 native host publication controls over six qualified Source forms')
    except BaseException:
        data['status']='failed';save();raise


if __name__=='__main__':main()
