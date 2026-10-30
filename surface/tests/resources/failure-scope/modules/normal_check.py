#!/usr/bin/env python3
"""Actual normal source/context/export/editor qualification for the candidate."""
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
    p.add_argument('--lake',required=True,type=Path)
    p.add_argument('--artifacts',required=True,type=Path)
    args=p.parse_args();out=args.artifacts.resolve();out.mkdir(parents=True,exist_ok=False)
    lake=args.lake.absolute();pin=subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip()
    assert not subprocess.check_output(['git','status','--porcelain','--','core','surface/compiler',
        'surface/tools',str(HERE.relative_to(ROOT))],cwd=ROOT,text=True).strip()
    provider=out/'provider.vive'
    provider.write_text(scopes.moved_imports((scopes.BASE/'provider.vive').read_text(),scopes.BASE,out))
    contract=json.loads((HERE/'public-cases.json').read_text())
    data=dict(status='running',source_revision=pin,source_dirty=False,commands=[],public_admission=True,
        scope='Normal-process candidate qualification: source/API/contexts/exports and provider-bound root editing. Core exports are admitted, not executed by this receiver; native/reference behavior is separate.')
    def save():
        tmp=out/'report.tmp';tmp.write_text(json.dumps(data,indent=2)+'\n');tmp.replace(out/'report.json')
    def norm(s):return str(s).replace(str(out),'$RUNS').replace(str(lake),'$LAKE').replace(str(ROOT),'$VIVE_ROOT')
    def run(label,argv,expected=0):
        result=subprocess.run(list(map(str,argv)),cwd=ROOT,capture_output=True,text=True,timeout=180)
        data['commands'].append(dict(label=label,argv=[norm(a) for a in argv],exit_code=result.returncode,
            stdout=norm(result.stdout),stderr=norm(result.stderr)));save()
        assert result.returncode==expected,(label,result.stdout,result.stderr)
        assert not (result.stderr if expected==0 else result.stdout)
        text=result.stdout if expected==0 else result.stderr
        return json.loads(text) if text else None
    save()
    try:
        for policy in contract['policies']:
            directory=out/policy;directory.mkdir();entry=fixtures.write(directory,policy)
            original=entry.read_text();dependencies={p:p.read_bytes() for p in directory.glob('*.vive') if p!=entry}
            for engine in contract['engines']:
                entry.write_text(original)
                options=['--core-library',provider,'--core-query',engine,'--lake',lake]
                for action in contract['source_commands']:
                    label=policy+'-'+engine+'-'+action
                    if action.startswith('context-'):
                        argv=[sys.executable,ROOT/'surface/tools/context.py',entry,'--entry','run','--dependencies',
                              '--format',action.removeprefix('context-'),*options]
                    else:
                        command='emit-core-export' if action.endswith('-export') else action
                        argv=[ROOT/'surface/vive',command,entry,'--entry','run',*options]
                        if action.endswith('-export'):
                            destination=directory/(engine+'-'+action+'.vive')
                            argv+=['--calls',action.removesuffix('-export'),'--output',destination]
                    reply=run(label,argv)
                    if action=='check':assert reply['status']=='checked' and reply['core_admission']=='not-run'
                    elif action=='api':
                        assert reply['functions']=={'run':contract['api_run']}
                        assert all(name not in json.dumps(reply) for name in contract['forbidden_api_names'])
                    elif action.startswith('context-'):
                        assert reply['public_admission'] and not reply['experimental']
                        for key,value in contract['context_boundaries'].items():assert reply['boundaries'][key]==value
                        if 'files' in reply:
                            assert reply['files']=={p.name:p.read_text() for p in [entry,*dependencies]}
                        else:
                            assert reply['resources']['worker.HeldChoice']['trap_finalizer']=='worker.close_choice'
                            assert 'using '+policy in reply['functions']['worker.run']['body']
                    else:
                        assert reply is None and destination.read_text()
                        core=subprocess.run([str(ROOT/'core/.lake/build/bin/vive'),'check',str(destination)],
                            cwd=ROOT,capture_output=True,text=True,timeout=180)
                        data['commands'].append(dict(label=label+'-admit',argv=[norm(a) for a in core.args],
                            exit_code=core.returncode,stdout=norm(core.stdout),stderr=norm(core.stderr)));save()
                        assert core.returncode==0 and not core.stderr
                edit=[ROOT/'surface/vive','edit'];base=[entry,'--entry','run',*options]
                before=run(policy+'-'+engine+'-inspect',[*edit,'inspect',*base])
                assert before['validation']=='surface-check-passed' and before['core_admission']=='not-run'
                body=directory/'replacement.txt';body.write_text(contract['root_edit']['body'])
                reply=run(policy+'-'+engine+'-apply',[*edit,'apply',*base,
                    '--expect',before['revision'],'--body-file',body])
                assert reply['status']=='applied' and reply['core_admission']=='not-run'
                assert reply['revision']!=before['revision']
                assert entry.read_text()==original.replace(before['body'],contract['root_edit']['body'],1)
                failed=run(policy+'-'+engine+'-stale-retry',[*edit,'apply',*base,
                    '--expect',before['revision'],'--body-file',body],2)
                assert failed['code']=='E_STALE'
                current=run(policy+'-'+engine+'-current',[*edit,'inspect',*base])
                unchanged=entry.read_bytes()
                def stale(label,revision):
                    refused=run(policy+'-'+engine+'-'+label,[*edit,'apply',*base,
                        '--expect',revision,'--body-file',body],2)
                    assert refused['code']=='E_STALE' and entry.read_bytes()==unchanged
                for dependency,contents in dependencies.items():
                    dependency.write_bytes(contents+b'\n// private source changed\n')
                    stale('changed-'+dependency.stem,current['revision']);dependency.write_bytes(contents)
                worker=directory/'worker.vive';contents=worker.read_bytes()
                for name in ('left.vive','right.vive'):(directory/name).write_bytes(contents)
                worker.unlink();worker.symlink_to('left.vive')
                linked=run(policy+'-'+engine+'-linked',[*edit,'inspect',*base])
                worker.unlink();worker.symlink_to('right.vive')
                stale('equal-byte-retarget',linked['revision'])
                worker.unlink();worker.write_bytes(contents)
                original_provider=provider.read_bytes();provider.write_bytes(original_provider+b'\n# private provider edit\n')
                stale('changed-provider',current['revision']);provider.write_bytes(original_provider)
                assert all(p.read_bytes()==contents for p,contents in dependencies.items())
        assert len(data['commands'])==72
        data['status']='passed';save();print('PASS: 72 normal command/Core admission results, root edits and dependency/provider refusals')
    except BaseException:
        data['status']='failed';save();raise


if __name__=='__main__':main()
