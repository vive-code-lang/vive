#!/usr/bin/env python3
"""Keep a real-process baseline before ordinary module admission changes."""
import argparse
import importlib
import json
from pathlib import Path
import subprocess
import sys

ROOT=Path(__file__).resolve().parents[5]
sys.path.insert(0,str(ROOT))
fixtures=importlib.import_module('surface.tests.resources.failure-scope.modules.fixtures')
HERE=Path(__file__).resolve().parent


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--lake',required=True,type=Path)
    p.add_argument('--artifacts',required=True,type=Path)
    args=p.parse_args();out=args.artifacts.resolve();out.mkdir(parents=True,exist_ok=False)
    lake=args.lake.absolute();pin=subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip()
    assert not subprocess.check_output(['git','status','--porcelain','--','core','surface/compiler',
        'surface/tools',str(HERE.relative_to(ROOT))],cwd=ROOT,text=True).strip()
    provider=ROOT/'surface/tests/resources/stored-choice/lossless/provider.vive'
    contract=json.loads((HERE/'public-cases.json').read_text())
    data=dict(status='running',source_revision=pin,source_dirty=False,commands=[],
        scope='Pre-admission baseline: normal source/context/export commands refuse module scopes; inspection can return a failed-validation body, application refuses. No public admission or new runtime qualification.')
    def save():
        tmp=out/'report.tmp';tmp.write_text(json.dumps(data,indent=2)+'\n');tmp.replace(out/'report.json')
    def norm(s):return str(s).replace(str(out),'$RUNS').replace(str(lake),'$LAKE').replace(str(ROOT),'$VIVE_ROOT')
    def run(label,argv,expected):
        result=subprocess.run(list(map(str,argv)),cwd=ROOT,capture_output=True,text=True,timeout=180)
        data['commands'].append(dict(label=label,argv=[norm(a) for a in argv],exit_code=result.returncode,
            stdout=norm(result.stdout),stderr=norm(result.stderr)));save()
        assert result.returncode==expected,(label,result.stdout,result.stderr)
        assert not (result.stderr if expected==0 else result.stdout)
        return json.loads(result.stdout if expected==0 else result.stderr)
    save()
    try:
        for policy in contract['policies']:
            directory=out/policy;directory.mkdir();entry=fixtures.write(directory,policy)
            before={p:p.read_bytes() for p in directory.glob('*.vive')}
            for engine in contract['engines']:
                options=['--core-library',provider,'--core-query',engine,'--lake',lake]
                for action in contract['source_commands']:
                    label=policy+'-'+engine+'-'+action
                    if action.startswith('context-'):
                        argv=[sys.executable,ROOT/'surface/tools/context.py',entry,'--entry','run',
                              '--format',action.removeprefix('context-'),*options]
                    else:
                        command='emit-core-export' if action.endswith('-export') else action
                        argv=[ROOT/'surface/vive',command,entry,'--entry','run',*options]
                        if action.endswith('-export'):
                            destination=directory/(engine+'-'+action+'.vive')
                            argv+=['--calls',action.removesuffix('-export'),'--output',destination]
                    reply=run(label,argv,2)
                    assert reply['diagnostic']['code']=='S_SCOPE'
                    if action.endswith('-export'):assert not destination.exists()
                edit=[ROOT/'surface/vive','edit'];base=[entry,'--entry','run',*options]
                inspection=run(policy+'-'+engine+'-inspect',[*edit,'inspect',*base],0)
                assert inspection['validation']=='surface-check-failed'
                assert inspection['diagnostic']['code']=='S_SCOPE' and inspection['core_admission']=='not-run'
                body=directory/'replacement.txt';body.write_text(contract['root_edit']['body'])
                refused=run(policy+'-'+engine+'-apply',[*edit,'apply',*base,
                    '--expect',inspection['revision'],'--body-file',body],2)
                assert refused['diagnostic']['code']=='S_SCOPE'
                assert all(p.read_bytes()==contents for p,contents in before.items())
        assert len(data['commands'])==36
        data['status']='passed';save();print('PASS: 36 actual pre-admission commands, no source publication')
    except BaseException:
        data['status']='failed';save();raise


if __name__=='__main__':main()
