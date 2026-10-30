#!/usr/bin/env python3
"""Actual context processes preserve engine equivalence and closed admission."""
import argparse
import importlib
import json
from pathlib import Path
import subprocess
import sys

ROOT=Path(__file__).resolve().parents[4]
sys.path.insert(0,str(ROOT))
fixtures=importlib.import_module('surface.tests.resources.failure-scope.modules.fixtures')


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--lake',required=True,type=Path)
    p.add_argument('--core-tools-built-from',required=True)
    p.add_argument('--artifacts',required=True,type=Path)
    args=p.parse_args();out=args.artifacts.resolve();out.mkdir(parents=True,exist_ok=False)
    lake=args.lake.absolute();pin=subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip()
    built=subprocess.check_output(['git','rev-parse',args.core_tools_built_from],cwd=ROOT,text=True).strip()
    assert not subprocess.check_output(['git','diff',built,pin,'--','core'],cwd=ROOT,text=True).strip()
    assert not subprocess.check_output(['git','status','--porcelain','--','core','surface/compiler','surface/tools',
        str(Path(__file__).relative_to(ROOT))],cwd=ROOT,text=True).strip()
    report=dict(status='running',source_revision=pin,core_tools_built_from=built,source_dirty=False,commands=[],
        scope='Nine read-only context CLI invocations. Declaration engines agree; module failure scopes remain closed. No Core/provider execution or timing/token claim.')
    def save():
        tmp=out/'report.tmp';tmp.write_text(json.dumps(report,indent=2)+'\n');tmp.replace(out/'report.json')
    def norm(s):return str(s).replace(str(out),'$RUNS').replace(str(lake),'$LAKE').replace(str(ROOT),'$VIVE_ROOT')
    def run(label,source,provider,*extra,expected=0,entry='choose'):
        argv=[sys.executable,ROOT/'surface/tools/context.py',source,'--entry',entry,
            '--core-library',provider,'--lake',lake,*extra]
        result=subprocess.run(list(map(str,argv)),cwd=ROOT,capture_output=True,text=True,timeout=180)
        report['commands'].append(dict(label=label,argv=[norm(a) for a in argv],exit_code=result.returncode,
            stdout=norm(result.stdout),stderr=norm(result.stderr)));save()
        assert result.returncode==expected,(label,result.stdout,result.stderr)
        assert not (result.stderr if expected==0 else result.stdout)
        return json.loads(result.stdout if expected==0 else result.stderr)
    save()
    try:
        here=Path(__file__).resolve().parent/'fixtures';source=here/'client.vive';provider=here/'provider.vive'
        before={p:p.read_bytes() for p in here.glob('*.vive')};replies={}
        for engine in ('interpreted','compiled'):
            for mode in ('structured','source','auto'):
                value=run(engine+'-'+mode,source,provider,'--core-query',engine,'--format',mode)
                assert value['boundaries']['core_admission']=='not-run'
                assert 'libraries unbound' in value['boundaries']['revision']
                replies[engine,mode]=value
        for mode in ('structured','source','auto'):assert replies['interpreted',mode]==replies['compiled',mode]
        assert run('default-interpreted',source,provider)==replies['interpreted','structured']
        module=out/'modules';module.mkdir();entry=fixtures.write(module)
        marked_provider=ROOT/'surface/tests/resources/stored-choice/lossless/provider.vive'
        for engine in ('interpreted','compiled'):
            value=run('closed-module-'+engine,entry,marked_provider,'--core-query',engine,expected=2,entry='run')
            assert value['diagnostic']['code']=='S_SCOPE'
        assert all(p.read_bytes()==data for p,data in before.items())
        assert len(report['commands'])==9
        report['status']='passed';save();print('PASS: 9 actual context commands, identical engines and closed module gate')
    except BaseException:
        report['status']='failed';save();raise


if __name__=='__main__':main()
