#!/usr/bin/env python3
"""Normal commands must reject a valid Core provider retaining a finalizer duty."""
import argparse
import importlib
import json
from pathlib import Path
import subprocess
import sys

ROOT=Path(__file__).resolve().parents[5]
sys.path.insert(0,str(ROOT))
fixtures=importlib.import_module('surface.tests.resources.failure-scope.modules.fixtures')
scopes=importlib.import_module('surface.tests.resources.failure-scope.check')
HERE=Path(__file__).resolve().parent


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--lake',type=Path,required=True)
    p.add_argument('--artifacts',type=Path,required=True)
    args=p.parse_args();out=args.artifacts.resolve();out.mkdir(parents=True,exist_ok=False)
    lake=args.lake.absolute();provider=out/'provider.vive'
    original=scopes.moved_imports((scopes.BASE/'provider.vive').read_text(),scopes.BASE,out)
    retained=(HERE.parent/'retained-provider.vive').read_text()
    start=retained.index('proc take_choice');end=retained.index('proc fail_work')
    retained=retained[:start]+'''proc take_choice in owner:HeldChoice value?:word code?:word ok value err code
  locals stored:word
  unpack owner stored
  move value stored
  return ok
end

proc close_choice in owner:HeldChoice done?:word code?:word ok done err owner code
  set code 2
  return err
end

'''+retained[end:]
    pin=subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip()
    assert not subprocess.check_output(['git','status','--porcelain','--','core','surface/compiler',
        'surface/tools',str(HERE.relative_to(ROOT))],cwd=ROOT,text=True).strip()
    contract=json.loads((HERE/'public-cases.json').read_text())
    data=dict(status='running',source_revision=pin,source_dirty=False,commands=[],
        scope='Valid Core finalizer returns its owner on refusal; all normal module source/context/export paths must refuse between accepted restored snapshots. No provider operation is executed.')
    def save():
        tmp=out/'report.tmp';tmp.write_text(json.dumps(data,indent=2)+'\n');tmp.replace(out/'report.json')
    def norm(s):return str(s).replace(str(out),'$RUNS').replace(str(lake),'$LAKE').replace(str(ROOT),'$VIVE_ROOT')
    def run(label,argv,expected=0):
        result=subprocess.run(list(map(str,argv)),cwd=ROOT,capture_output=True,text=True,timeout=180)
        data['commands'].append(dict(label=label,argv=[norm(a) for a in argv],exit_code=result.returncode,
            stdout=norm(result.stdout),stderr=norm(result.stderr)));save()
        assert result.returncode==expected,(label,result.stdout,result.stderr)
        assert not (result.stderr if expected==0 else result.stdout)
        return json.loads(result.stderr) if expected else None
    save()
    try:
        for stage,text in (('original',original),('retaining',retained),('restored',original)):
            provider.write_text(text)
            run(stage+'-core-check',[ROOT/'core/.lake/build/bin/vive','check',provider])
            for policy in contract['policies']:
                directory=out/policy;directory.mkdir(exist_ok=True);entry=fixtures.write(directory,policy)
                for engine in contract['engines']:
                    options=['--core-library',provider,'--core-query',engine,'--lake',lake]
                    for action in contract['source_commands']:
                        label='-'.join((stage,policy,engine,action));previous=None
                        if action.startswith('context-'):
                            argv=[sys.executable,ROOT/'surface/tools/context.py',entry,'--entry','run','--dependencies',
                                  '--format',action.removeprefix('context-'),*options]
                        else:
                            argv=[ROOT/'surface/vive','emit-core-export' if action.endswith('-export') else action,
                                  entry,'--entry','run',*options]
                            if action.endswith('-export'):
                                destination=directory/(engine+'-'+action+'.vive')
                                previous=destination.read_bytes() if destination.exists() else None
                                argv+=['--calls',action.removesuffix('-export'),'--output',destination]
                        reply=run(label,argv,2 if stage=='retaining' else 0)
                        if stage=='retaining':
                            assert reply['diagnostic']['code']=='S_LIBRARY'
                            assert 'close_choice' in reply['diagnostic']['message']
                            if action.endswith('-export'):assert destination.read_bytes()==previous
        assert provider.read_text()==original and len(data['commands'])==87
        data['status']='passed';save();print('PASS: 87 provider/Core results, retaining finalizers refused without overwriting exports')
    except BaseException:
        data['status']='failed';save();raise


if __name__=='__main__':main()
