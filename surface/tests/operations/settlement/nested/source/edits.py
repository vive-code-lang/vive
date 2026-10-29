#!/usr/bin/env python3
"""Qualify parsed source against actual edits to one checked provider path."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[5]
CORE=ROOT/'core'
sys.path.insert(0,str(ROOT))
from surface.compiler.core_calls import CoreLibrary
from surface.compiler.frontend import Diagnostic
from surface.compiler.operation_source import probe


def main():
    if not __debug__:raise SystemExit('qualification requires assertions')
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifacts',type=Path,required=True)
    parser.add_argument('--lake',type=Path,required=True)
    parser.add_argument('--core-tools-built-from',required=True)
    parser.add_argument('--named-results',action='store_true',help='use the explicit named-result source controls')
    parser.add_argument('--result-row',action='store_true',help='use the canonical result-row source controls')
    parser.add_argument('--provider-scoped',action='store_true',help='use the lexical checked-provider controls')
    parser.add_argument('--source-module',action='store_true',help='use the internal module loader gate')
    parser.add_argument('--public-source',action='store_true',help='require normal CLI check, emission, context and refusals after each edit')
    args=parser.parse_args()
    if args.source_module and not args.provider_scoped:parser.error('--source-module requires --provider-scoped')
    if args.public_source and (not args.provider_scoped or args.source_module):
        parser.error('--public-source requires --provider-scoped without --source-module')
    out=args.artifacts.resolve();out.mkdir(parents=True,exist_ok=False)
    lake=args.lake.absolute()
    revision=subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip()
    tools=subprocess.check_output(['git','rev-parse',args.core_tools_built_from],cwd=ROOT,text=True).strip()
    assert revision==tools,'qualify matching source and tools'
    status=['git','status','--porcelain','--','surface/compiler','surface/tests/operations/settlement','core']
    if args.public_source:status+=['surface/tools']
    changes=subprocess.check_output(status,cwd=ROOT,text=True).splitlines();assert not changes
    if sum((args.named_results,args.result_row,args.provider_scoped))>1:parser.error('select one result profile')
    result_mode='scoped-row' if args.provider_scoped else 'canonical-row' if args.result_row else 'named' if args.named_results else 'positional-control'
    sources=HERE/'scoped' if args.provider_scoped else HERE/'row' if args.result_row else HERE/'named' if args.named_results else HERE
    corpus=json.loads((sources/'provider-edits.json').read_text())
    report=dict(status='running',source_revision=revision,core_tools_built_from=tools,
                working_changes=changes,commands=[],source_rejections=[],contracts=[],
                native_execution=False,public_surface_nesting=False,limits=corpus['limits'])
    if args.named_results:report['source_form']='named-success-results'
    if args.result_row:report['source_form']='canonical-result-row'
    if args.provider_scoped:report['source_form']='provider-scoped-row'
    if args.source_module:report['entry_route']='modules.load(experimental_nested=True)'
    if args.public_source:report['entry_route']='normal public CLI'

    def save():
        temp=out/'report.tmp';temp.write_text(json.dumps(report,indent=2)+'\n');temp.replace(out/'report.json')

    def run(label,argv,expected=0):
        proc=subprocess.run(list(map(str,argv)),cwd=ROOT,capture_output=True,text=True,timeout=180)
        norm=lambda s:s.replace(str(out),'$RUNS').replace(str(lake),'$LAKE').replace(str(ROOT),'$VIVE_ROOT')
        report['commands'].append(dict(label=label,argv=[norm(str(s)) for s in argv],
                                      exit_code=proc.returncode,stdout=norm(proc.stdout),stderr=norm(proc.stderr)))
        save();assert proc.returncode==expected,(label,proc.stdout,proc.stderr)
        if expected==0:assert not proc.stderr
        else:assert not proc.stdout and proc.stderr
        return proc

    save()
    try:
        provider=(CORE/'bench/resource/owned-read/protocol.vive').read_text()
        helper=(HERE.parent.parent/'generation/provider.vive.inc').read_text()
        authored=(sources/'generation.vive').read_text()
        start=provider.index('proc close_ready in');end=provider.index('\nend',start)+4
        original=provider[start:end]
        assert original.count('ok slot err slot')==1 and original.count('  return ok')==1
        added=original.replace('ok slot err slot','stamp?:word ok slot stamp err slot stamp')
        added=added.replace('  return ok','  set stamp 37\n  return ok')
        renamed=added.replace('ready','ticket')
        # Keep the public procedure name fixed; only its incoming formal changes.
        renamed=renamed.replace('close_ticket','close_ready')
        changed_mask=renamed.replace('err slot stamp','err slot ticket stamp')
        original_return='return (reused:1, following:value);' if args.named_results else 'return (1, value);'
        if args.result_row or args.provider_scoped:original_return='return (reused:1, revision:value);'
        assert authored.count(original_return)==1
        repaired=authored.replace(original_return,'drop(stamp); '+original_return)
        callee='close_ready' if args.provider_scoped else 'core.close_ready'
        assert repaired.count(callee+'()')==1
        explicit=repaired.replace(callee+'()',callee+'(ready:next)')
        repaired_explicit=explicit.replace('ready:next','ticket:next')

        for engine in corpus['engines']:
            directory=out/engine;directory.mkdir();path=directory/'protocol.vive';client=directory/'client.vive'

            def write(close):path.write_text(provider[:start]+close+provider[end:]+'\n'+helper)

            def query(stage,expected=0):
                result=run(engine+'-'+stage+'-query',[ROOT/'surface/vive','core-api',path,
                    '--lake',lake,'--core-query',engine],expected)
                return json.loads(result.stdout if expected==0 else result.stderr)

            def unit(source,interface):
                assert not args.public_source,'public qualification cannot fall back to a probe or internal loader'
                if args.source_module:
                    from surface.compiler.modules import load
                    authored=directory/'candidate.vive';authored.write_text(source)
                    checked=load(authored,CoreLibrary(path,interface,output_directory=directory),experimental_nested=True)
                    return checked.operation_body_units['finish']
                return probe(source,CoreLibrary(path,interface,output_directory=directory),source_name='candidate.vive',
                             result_mode=result_mode)

            def check(stage,source=None,interface=None,contract=None,expected=0):
                if source is not None:
                    if args.public_source:
                        candidate=directory/'candidate.vive';candidate.write_text(source)
                        key=engine+'-'+stage
                        checked=json.loads(run(key+'-surface-check',[ROOT/'surface/vive','check',candidate,
                            '--core-library',path,'--core-query',engine,'--lake',lake]).stdout)
                        assert checked['private_unit_profile']=='private-nested-operation-continuation' and checked['core_admission']=='not-run'
                        run(key+'-surface-emit',[ROOT/'surface/vive','emit-core-unit',candidate,'--entry','finish',
                            '--core-library',path,'--core-query',engine,'--lake',lake,'--output',client,'--map',directory/(stage+'.map.json')])
                        context=json.loads(run(key+'-surface-context',[sys.executable,ROOT/'surface/tools/context.py',candidate,
                            '--entry','finish','--format','structured','--core-library',path,'--lake',lake]).stdout)
                        fields=context['functions']['finish']
                        assert fields['admission']=='private-nested-operation-continuation' and not fields.get('experimental',False)
                        assert context['boundaries']['core_admission']=='not-run'
                        actual={edge:[f['name'] for f in fields['roles'] if f[edge]] for edge in ('entry','ok','err')}
                    else:
                        result=unit(source,interface);emitted,mappings=result.emit()
                        actual={edge:list(result.plan.boundary.roles(edge)) for edge in ('entry','ok','err')}
                        client.write_text(emitted)
                        (directory/(stage+'.map.json')).write_text(json.dumps(mappings,indent=2)+'\n')
                    assert actual==contract
                    report['contracts'].append(dict(engine=engine,stage=stage,outer=actual))
                return run(engine+'-'+stage+'-check',[CORE/'.lake/build/bin/vive','check',client],expected)

            def reject(stage,source,interface):
                if args.public_source:
                    candidate=directory/'candidate.vive';candidate.write_text(source)
                    result=run(engine+'-'+stage+'-surface-refusal',[ROOT/'surface/vive','check',candidate,
                        '--core-library',path,'--core-query',engine,'--lake',lake],2)
                    diagnostic=json.loads(result.stderr)['diagnostic']
                    assert diagnostic['code']==corpus['source_refusals_per_engine'][stage]
                    report['source_rejections'].append(dict(engine=engine,stage=stage,diagnostic=diagnostic))
                    save();return
                try:unit(source,interface)
                except Diagnostic as error:
                    assert error.code==corpus['source_refusals_per_engine'][stage]
                    report['source_rejections'].append(dict(engine=engine,stage=stage,diagnostic=error.record()))
                    save()
                else:raise AssertionError(stage+' unexpectedly admitted')

            write(original);before=query('before')
            assert not {'fixture_ready','decode_ack'} & {p['name'] for p in before['procedures']}
            check('before',authored,before,corpus['generation_contract'])
            write(added);interface=query('added')
            old=check('stale-client',expected=1)
            assert "'close_ready' expects 3 arguments" in old.stderr
            reject('added-output',authored,interface)
            check('repaired',repaired,interface,corpus['generation_contract'])
            write(renamed);interface=query('renamed')
            check('renamed-inferred',repaired,interface,corpus['generation_contract'])
            reject('stale-explicit-formal',explicit,interface)
            check('renamed-explicit',repaired_explicit,interface,corpus['generation_contract'])
            write(changed_mask);interface=query('masks')
            reject('changed-exit',repaired,interface)
            path.write_text(provider+'\n'+helper+'\n'+corpus['ambiguity_provider'])
            interface=query('ambiguity')
            reject('ambiguous-input',corpus['ambiguity_source'],interface)
            fix=corpus['ambiguity_repair']
            resolved=corpus['ambiguity_source'].replace(fix['old'],fix['new'])
            check('ambiguity-repaired',resolved,interface,corpus['ambiguity_contract'])
            path.write_text(provider+'\nthis is not a checked declaration\n')
            invalid=query('invalid',expected=3)
            assert invalid['status']=='tool-error' and 'rejected the program' in invalid['message']
        assert subprocess.check_output(status,cwd=ROOT,text=True).splitlines()==changes
        assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip()==revision
        assert len(report['commands'])==(62 if args.public_source else 24) and len(report['source_rejections'])==8 and len(report['contracts'])==10
        if args.public_source:report['public_surface_nesting']=True
        report['status']='passed';save()
        print(f'PASS: {len(report["commands"])} actual tool receipts, eight source refusals, both engines and explicit repairs')
    except BaseException:
        report['status']='failed';save();raise


if __name__=='__main__':main()
