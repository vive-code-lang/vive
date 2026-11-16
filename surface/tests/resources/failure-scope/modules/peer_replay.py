#!/usr/bin/env python3
"""Replay the retained peer sources and compare native execution with their observed histories."""
import argparse
import json
from pathlib import Path
import runpy
import subprocess
import sys
from unittest.mock import patch

ROOT=Path(__file__).resolve().parents[5]
HERE=Path(__file__).resolve().parent


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--artifacts',required=True,type=Path)
    p.add_argument('--core-tools-built-from',required=True)
    args=p.parse_args();out=args.artifacts.resolve();out.mkdir(parents=True,exist_ok=False)
    pin=subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip()
    built=subprocess.check_output(['git','rev-parse',args.core_tools_built_from],cwd=ROOT,text=True).strip()
    assert not subprocess.check_output(['git','diff',built,pin,'--','core'],cwd=ROOT,text=True).strip()
    assert not subprocess.check_output(['git','status','--porcelain','--','core','surface/tests/native.py','surface/tools/native_frontend.py',
        str(HERE.relative_to(ROOT))],cwd=ROOT,text=True).strip()
    packet=HERE/'peer-relay'
    data=dict(status='running',source_revision=pin,core_tools_built_from=built,source_dirty=False,
        author='Mogball / Vive Core',original_source='a6db753be9965f843b90b2a389151af751869421',
        route='Peer source fixtures and expected histories; native Surface admission and physical Core/C execution',
        scope='Two source refusals and eight exact original native histories per compiler; GCC sanitizers and Clang LTO. Not scripted Reference or a general native proof.',commands=[],source_checks=[],observations={})
    def save():
        tmp=out/'report.tmp';tmp.write_text(json.dumps(data,indent=2)+'\n');tmp.replace(out/'report.json')
    def norm(s):return str(s).replace(str(out),'$RUNS').replace(str(ROOT),'$VIVE_ROOT')
    original=subprocess.run
    sys.path.insert(0,str(ROOT))
    from surface.tests import native as frontend
    load=frontend.load
    def checked(path,*a,**kw):
        case=Path(path).parent.name
        try:result=load(path,*a,**kw)
        except frontend.Diagnostic as error:
            data['source_checks'].append(dict(case=case,diagnostic=error.record()));save();raise
        data['source_checks'].append(dict(case=case,scope=result.observation['failure_scope_report']));save()
        return result
    def observed(argv,*a,**kw):
        result=original(argv,*a,**kw)
        emitted=Path(argv[0]).name=='nativeC'
        data['commands'].append(dict(argv=[norm(x) for x in argv],exit_code=result.returncode,
            **({'stdout_bytes':len(result.stdout.encode())} if emitted else {'stdout':norm(result.stdout)}),
            stderr=norm(result.stderr)));save()
        assert not result.stderr, result.stderr
        return result
    save()
    try:
        sys.argv=[str(packet/'replay.py'),'--checkout',str(ROOT),'--artifacts',str(out/'run'),'--normal']
        with patch.object(subprocess,'run',observed),patch.object(frontend,'load',checked):
            runpy.run_path(str(packet/'replay.py'),run_name='__main__')
        assert [r['case'] for r in data['source_checks']]==[
            'live-through-alias','conditional-live-through-alias','close-before-alias']
        for row in data['source_checks'][:2]:
            assert row['diagnostic']['code']=='S_RESOURCE' and 'acquiring another owner' in row['diagnostic']['message']
        assert data['source_checks'][-1]['scope']['public_admission']
        for compiler in ('clang','gcc'):
            actual=(out/'run'/(compiler+'-physical.log')).read_text()
            assert actual==(packet/'observed'/(compiler+'-physical.log')).read_text()
            assert len(actual.splitlines())==8;data['observations'][compiler]=actual
        data['status']='passed';save();print('PASS: exact peer relay histories retained, 16 native observations')
    except BaseException:
        data['status']='failed';save();raise


if __name__=='__main__':main()
