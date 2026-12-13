#!/usr/bin/env python3
"""Exercise real selected queries against independent source/interface facts."""
import argparse
from copy import deepcopy
import json
from pathlib import Path
import shutil
import subprocess

from replay import check_facts

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]


def main():
    if not __debug__:
        raise SystemExit('selection qualification requires assertions')
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lake',type=Path,required=True)
    parser.add_argument('--artifacts',type=Path,required=True)
    args=parser.parse_args()
    lake=args.lake.absolute(); out=args.artifacts.resolve(); out.mkdir(parents=True,exist_ok=False)
    corpus=json.loads((HERE/'selection.json').read_text())
    facts=json.loads((HERE/'facts.json').read_text())
    operation_cases=json.loads((ROOT/'surface/authoring/operations/context-cases.json').read_text())
    status=['git','status','--porcelain','--','surface/compiler','surface/tests/interfaces','core']
    report=dict(status='running',source_revision=subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip(),
        working_changes=subprocess.check_output(status,cwd=ROOT,text=True).splitlines(),commands=[],
        limits='Fresh checked retrieval only; no native run, new lowering, source snapshot or agent-cost measurement.')

    def save():
        path=out/'report.tmp'; path.write_text(json.dumps(report,indent=2)+'\n'); path.replace(out/'report.json')

    def run(label,source,engine,selection=None,within=False,rejection=None,command='core-api',invalid=False):
        argv=[ROOT/'surface/vive',command,source]
        if command=='core-api': argv+=['--lake',lake,'--core-query',engine]
        for name in selection or []: argv+=['--select',name]
        if within: argv+=['--within']
        result=subprocess.run(list(map(str,argv)),cwd=ROOT,capture_output=True,text=True,timeout=180)
        norm=lambda s:s.replace(str(out),'$RUNS').replace(str(lake),'$LAKE').replace(str(ROOT),'$VIVE_ROOT')
        report['commands'].append(dict(label=label,argv=[norm(str(s)) for s in argv],
            exit_code=result.returncode,stdout=norm(result.stdout),stderr=norm(result.stderr))); save()
        assert result.returncode==(2 if invalid else 3 if rejection else 0),(label,result.stderr)
        assert not (result.stdout if rejection else result.stderr),label
        if rejection:
            error=json.loads(result.stderr)
            if invalid:
                assert error['diagnostic']['code']=='S_CORE_REJECTED', (label,error)
                assert rejection in error['diagnostic']['message'],(label,error)
            else:
                assert error['status']=='tool-error' and rejection in error['message'],(label,error)
            return
        return json.loads(result.stdout)

    def exact_selection(actual,full,case):
        assert [p['name'] for p in actual['procedures']]==case['procedures']
        assert [n['name'] for n in actual['nominals']]==case['nominals']
        wanted=deepcopy(full)
        wanted['procedures']=[p for p in wanted['procedures'] if p['name'] in case['procedures']]
        wanted['nominals']=[n for n in wanted['nominals'] if n['name'] in case['nominals']]
        assert actual==wanted

    save()
    try:
        observations={}
        for engine in ('interpreted','compiled'):
            full={}
            for source,within in [('client.vive',False),('provider.vive',False),('provider.vive',True)]:
                key=(source,within)
                full[key]=run(engine+'-full-'+source+('-lexical' if within else ''),HERE/source,engine,within=within)
            check_facts(full[('client.vive',False)],facts)
            for case in corpus['positive']:
                within=case.get('within',False)
                selected=run(engine+'-'+case['id'],HERE/case['source'],engine,case['select'],within)
                exact_selection(selected,full[(case['source'],within)],case)
                observations[(engine,case['id'])]=selected
            for case in corpus['negative']:
                run(engine+'-'+case['id'],HERE/case['source'],engine,case['select'],
                    rejection=case['message'], invalid=case['id']=='invalid-provider')
            provider=ROOT/'core/bench/resource/owned-read/protocol.vive'
            all_operations=run(engine+'-full-operations',provider,engine)
            for case in operation_cases['cases']:
                selected=run(engine+'-'+case['id'],provider,engine,case['operations'])
                exact_selection(selected,all_operations,dict(procedures=case['operations'],nominals=case['nominals']))
                for p in selected['procedures']:
                    for edge,names in case['roles'].get(p['name'],{}).items():
                        assert [f['name'] for f in p['formals'] if f[edge]]==names
                observations[(engine,case['id'])]=selected
        for case in corpus['positive']+operation_cases['cases']:
            assert observations[('interpreted',case['id'])]==observations[('compiled',case['id'])]

        changed=out/'provider-change'; changed.mkdir()
        for name in ('client.vive','provider.vive','other.vive'): shutil.copyfile(HERE/name,changed/name)
        before=run('before-provider-edit',changed/'client.vive','compiled',['try_consume'])
        provider=changed/'provider.vive'; original=provider.read_text()
        altered=original.replace('ok refused err ticket refused','ok refused err refused')
        altered=altered.replace('  eq refused 0 else retain\n  unpack ticket value',
                                '  unpack ticket value\n  eq refused 0 else retain')
        assert altered!=original; provider.write_text(altered)
        after=run('after-provider-edit',changed/'client.vive','compiled',['try_consume'])
        assert before['procedures'][0]['formals'][0]['err'] is True
        expected=deepcopy(before); expected['procedures'][0]['formals'][0]['err']=False
        assert after==expected
        provider.write_text(altered+'\nthis is not a checked declaration\n')
        run('invalid-provider-after-success',changed/'client.vive','compiled',['try_consume'],
            rejection='expected an import', invalid=True)
        for command in ('check','api','emit-core','emit-core-export','signature','run','build'):
            run('wrong-command-'+command,HERE/'client.vive','compiled',['client'],command=command,rejection='--select requires core-api')
        assert report['working_changes']==subprocess.check_output(status,cwd=ROOT,text=True).splitlines()
        report.update(status='passed',positive_queries=18,negative_queries=10,provider_edit_checks=3,wrong_command_rejections=7)
        save(); print(f"PASS: {len(report['commands'])} actual CLI receipts; both engines, visibility, duties and linked-provider freshness")
    except BaseException:
        report['status']='failed'; save(); raise


if __name__=='__main__': main()
