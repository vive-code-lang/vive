#!/usr/bin/env python3
"""Actual same-path provider edits must invalidate incomplete internal plans."""
import argparse
from copy import deepcopy
import json
from pathlib import Path
import subprocess
import sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[5]
CORE=ROOT/'core'
sys.path.insert(0,str(ROOT))
from surface.compiler.core_calls import CoreLibrary
from surface.compiler.operation_trees import derive, emit_private


def main():
    if not __debug__:raise SystemExit('qualification requires assertions')
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifacts',type=Path,required=True)
    parser.add_argument('--lake',type=Path,required=True)
    parser.add_argument('--core-tools-built-from',required=True)
    args=parser.parse_args();out=args.artifacts.resolve();out.mkdir(parents=True,exist_ok=False)
    lake=args.lake.absolute()
    revision=subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip()
    tools=subprocess.check_output(['git','rev-parse',args.core_tools_built_from],cwd=ROOT,text=True).strip()
    assert revision==tools,'qualify matching source and tools'
    status=['git','status','--porcelain','--','surface/compiler','surface/tests/operations/settlement','core']
    changes=subprocess.check_output(status,cwd=ROOT,text=True).splitlines();assert not changes
    corpus=json.loads((HERE/'cases.json').read_text())
    report=dict(status='running',source_revision=revision,core_tools_built_from=tools,
        working_changes=changes,commands=[],plan_rejections=[],contracts=[],
        scope='internal plan freshness and Core source admission; no public source nesting or native claim')

    def save():
        temp=out/'report.tmp';temp.write_text(json.dumps(report,indent=2)+'\n');temp.replace(out/'report.json')

    def run(label,argv,expected=0):
        proc=subprocess.run(list(map(str,argv)),cwd=ROOT,capture_output=True,text=True,timeout=180)
        norm=lambda s:s.replace(str(out),'$RUNS').replace(str(lake),'$LAKE').replace(str(ROOT),'$VIVE_ROOT')
        receipt=dict(label=label,argv=[norm(str(s)) for s in argv],exit_code=proc.returncode,
                     stdout=norm(proc.stdout),stderr=norm(proc.stderr))
        report['commands'].append(receipt);save()
        assert proc.returncode==expected,(label,proc.stdout,proc.stderr)
        if expected==0:assert not proc.stderr
        else:assert not proc.stdout and proc.stderr
        return proc

    def plan(interface,path,source):
        result=derive(CoreLibrary(path,interface),source['operation'],source['arms'])
        boundary={edge:list(result.boundary.roles(edge)) for edge in ('entry','ok','err')}
        assert boundary==corpus['expected_contract']
        return result

    def rejected(label,interface,path,source,diagnostic):
        try:plan(interface,path,source)
        except ValueError as error:
            assert diagnostic in str(error),(label,str(error))
            report['plan_rejections'].append(dict(label=label,diagnostic=str(error)));save()
        else:raise AssertionError(label+' unexpectedly admitted')

    save()
    try:
        provider=(CORE/'bench/resource/owned-read/protocol.vive').read_text()
        helper=(HERE/'provider.vive.inc').read_text()
        for engine in ('interpreted','compiled'):
            directory=out/engine;directory.mkdir();path=directory/'protocol.vive';client=directory/'client.vive'
            path.write_text(provider+'\n'+helper)

            def query(stage,expected=0):
                return run(engine+'-'+stage+'-query',[ROOT/'surface/vive','core-api',path,
                    '--lake',lake,'--core-query',engine],expected)

            def check(stage,result=None,expected=0):
                if result is not None:client.write_text('import protocol.vive\n\n'+emit_private(result,'finish'))
                return run(engine+'-'+stage+'-check',[CORE/'.lake/build/bin/vive','check',client],expected)

            before=json.loads(query('before').stdout)
            assert not {'fixture_ready','decode_ack'} & {p['name'] for p in before['procedures']}
            original=plan(before,path,corpus['plan']);check('before',original)
            old='size?:word ok slot size err slot size'
            assert helper.count(old)==1 and helper.count('  slice.len size slot')==1
            changed=helper.replace(old,'size?:word stamp?:word ok slot size stamp err slot size stamp')
            changed=changed.replace('  slice.len size slot','  slice.len size slot\n  set stamp 37')
            path.write_text(provider+'\n'+changed)
            added=json.loads(query('added').stdout)
            proc=next(p for p in added['procedures'] if p['name']=='fixture_measure_root')
            stamp=proc['formals'][-1]
            assert stamp['name']=='stamp' and stamp['ty']=={'kind':'word'}
            assert (stamp['entry'],stamp['ok'],stamp['err'])==(False,True,True)
            stale=check('stale-client',expected=1)
            assert "'fixture_measure_root' expects 3 arguments" in stale.stderr
            rejected(engine+'-missing-actual',added,path,corpus['plan'],'every checked callee formal')
            repaired=deepcopy(corpus['plan']);call=repaired['arms']['ok'][1]
            call['actuals']['stamp']='observed_stamp'
            rejected(engine+'-lost-output',added,path,repaired,'every live duty')
            for edge in ('ok','err'):call[edge].insert(0,{'drop':'observed_stamp'})
            check('repaired',plan(added,path,repaired))
            renamed=changed.replace('slot','view').replace('size','count')
            path.write_text(provider+'\n'+renamed)
            renamed_interface=json.loads(query('renamed').stdout)
            call['actuals']={corpus['renamed_formals'].get(k,k):v for k,v in call['actuals'].items()}
            check('renamed',plan(renamed_interface,path,repaired))
            report['contracts'].append(dict(engine=engine,outer=corpus['expected_contract'],
                new_role=dict(name=stamp['name'],type=stamp['ty'],entry=stamp['entry'],ok=stamp['ok'],err=stamp['err'])))
            path.write_text(provider+'\n'+renamed+'\nthis is not a checked declaration\n')
            invalid=query('invalid',expected=3);error=json.loads(invalid.stderr)
            assert error['status']=='tool-error' and 'rejected the program' in error['message']
        assert subprocess.check_output(status,cwd=ROOT,text=True).splitlines()==changes
        assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip()==revision
        assert len(report['commands'])==16 and len(report['plan_rejections'])==4
        report.update(status='passed',native_execution=False,public_surface_nesting=False)
        save();print('PASS: 16 actual query/check receipts, four plan refusals, both engines and same-path edits')
    except BaseException:
        report['status']='failed';save();raise


if __name__=='__main__':main()
