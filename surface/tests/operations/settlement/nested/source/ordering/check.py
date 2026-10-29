#!/usr/bin/env python3
"""Run public legacy returns through Core and native positional observation."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[6]
CORE=ROOT/'core'
PROFILES={'clang_O0':['-O0'],'clang_O2':['-O2'],
    'sanitized':['-O1','-g','-fsanitize=address,undefined','-fno-sanitize-recover=all','-fno-omit-frame-pointer']}
ENVIRONMENT={'ASAN_OPTIONS':'detect_leaks=1','UBSAN_OPTIONS':'halt_on_error=1'}


def main():
    if not __debug__:raise SystemExit('qualification requires assertions')
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifacts',type=Path,required=True)
    parser.add_argument('--lake',type=Path,required=True)
    parser.add_argument('--core-tools-built-from',required=True)
    parser.add_argument('--candidate',choices=('named','membership','row','row-branches','scoped-branches'),help='isolated repair probe; omit for the actual public loader control')
    parser.add_argument('--public-source',action='store_true',help='require normal CLI emission of the scoped branch corpus; no probe fallback')
    args=parser.parse_args();out=args.artifacts.resolve();out.mkdir(parents=True,exist_ok=False)
    if args.public_source and args.candidate!='scoped-branches':parser.error('--public-source requires --candidate scoped-branches')
    lake=args.lake.absolute()
    revision=subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip()
    tools=subprocess.check_output(['git','rev-parse',args.core_tools_built_from],cwd=ROOT,text=True).strip()
    assert revision==tools,'qualify matching source and tools'
    status=['git','status','--porcelain','--','surface/compiler','surface/tests/operations/settlement',
            'surface/tests/results/Reference.lean','core']
    changes=subprocess.check_output(status,cwd=ROOT,text=True).splitlines();assert not changes
    if args.public_source:
        assert not subprocess.check_output(['git','status','--porcelain','--','surface/tools'],cwd=ROOT,text=True).strip()
    corpus=json.loads((HERE/'cases.json').read_text())
    scoped=args.candidate=='scoped-branches'
    row_mode=args.candidate in ('row','row-branches','scoped-branches')
    branching=args.candidate in ('row-branches','scoped-branches')
    row_cases=json.loads((HERE.parent/'row/cases.json').read_text()) if row_mode else None
    variants=['baseline','permuted','wrong-values','refused']
    if args.candidate=='row':variants.append('crossing-rename')
    if branching:variants+=['child-refused','child-permuted','wrong-child-values']
    report=dict(status='running',source_revision=revision,core_tools_built_from=tools,
                working_changes=changes,environment=ENVIRONMENT,commands=[],observations={},
                scope='existing public role-membership return ordering; no positional candidate admission')
    if args.candidate:
        report.update(scope='isolated named-result compatibility candidate; public loader unchanged',
                      candidate=args.candidate,derived_contracts={})
    if row_mode:report['scope']='isolated canonical result row; public loader unchanged'
    if scoped:report['scope']='isolated provider-scoped result row; public loader unchanged'
    if args.public_source:report.update(scope='public CLI provider-scoped result row',entry_route='normal public CLI')

    def expectation(variant, *, reference=False):
        if variant=='refused':return corpus['reference_refusal' if reference else 'ordinary_refusal']
        if branching:
            key=('wrong_child_words' if variant=='wrong-child-values' else
                 'child_refusal_words' if variant in ('child-refused','child-permuted') else
                 'wrong_success_words' if variant=='wrong-values' else 'success_words')
            return dict(ok=True,words=row_cases['distinct_branches'][key])
        if variant=='crossing-rename':return dict(ok=True,words=row_cases['crossing_words'])
        return corpus['admitted_wrong_policy']['observed'] if variant=='wrong-values' else corpus['ordinary_success']

    def save():
        temp=out/'report.tmp';temp.write_text(json.dumps(report,indent=2)+'\n');temp.replace(out/'report.json')

    def run(label,argv,export=False):
        proc=subprocess.run(list(map(str,argv)),cwd=CORE,capture_output=True,text=True,timeout=180,
                            env={**os.environ,**ENVIRONMENT})
        norm=lambda s:s.replace(str(out),'$RUNS').replace(str(lake),'$LAKE').replace(str(ROOT),'$VIVE_ROOT')
        row=dict(label=label,argv=[norm(str(s)) for s in argv],exit_code=proc.returncode,
                 stdout=norm(proc.stdout),stderr=norm(proc.stderr))
        if export:row.update(stdout='Generated C remains outside Git.',stdout_bytes=len(proc.stdout.encode()))
        report['commands'].append(row);save();assert proc.returncode==0 and not proc.stderr,(label,proc.stderr)
        return proc.stdout

    save()
    try:
        cc=shutil.which('clang');assert cc,'Clang required'
        run('clang-version',[cc,'--version'])
        base=(CORE/'bench/resource/owned-read/protocol.vive').read_text()
        original=(HERE/corpus['legacy_source']).read_text()
        if args.candidate=='named':
            named=json.loads((HERE.parent/'named/cases.json').read_text())
            original=named['positive']['source']
        if row_mode:original=row_cases['distinct_branches']['source'] if branching else row_cases['source']
        if scoped:
            assert original.count('core.fixture_choice()')==1
            original=original.replace('core.fixture_choice()', 'fixture_choice()')
        for variant in variants:
            directory=out/variant;directory.mkdir();path=directory/'protocol.vive'
            candidate=original;provider=base
            if branching:
                if variant in ('permuted','child-permuted'):
                    candidate=candidate.replace('first:7, second:11','second:11, first:7').replace('first:13, second:19','second:19, first:13')
                if variant=='wrong-values':candidate=candidate.replace('first:7, second:11','first:11, second:7')
                if variant=='wrong-child-values':candidate=candidate.replace('first:13, second:19','first:19, second:13')
                helper=row_cases['distinct_branches']['helper']
                if variant in ('child-refused','child-permuted','wrong-child-values'):
                    assert helper.count('  return ok')==1
                    helper=helper.replace('  return ok','  return err')
                provider+='\n'+helper
            elif args.candidate=='row':
                if variant=='permuted':candidate=row_cases['permuted']
                if variant=='wrong-values':candidate=original.replace('first:1, second:2','first:2, second:1')
                if variant=='crossing-rename':candidate=row_cases['crossing_rename']
            elif variant in ('permuted','wrong-values'):
                if args.candidate=='named':
                    candidate=(named['positive']['permuted'] if variant=='permuted' else
                               original.replace('first:a, second:b','first:b, second:a'))
                else:
                    edit=corpus['return_permutation' if variant=='permuted' else 'admitted_wrong_policy']
                    assert candidate.count(edit['old'])==1;candidate=candidate.replace(edit['old'],edit['new'])
            if variant=='refused':
                start=provider.index('proc close_ready in');end=provider.index('\nend',start)
                body=provider[start:end];assert body.count('  return ok')==1
                provider=provider[:start]+body.replace('  return ok','  return err')+provider[end:]
            path.write_text(provider)
            source=directory/'legacy.vive';source.write_text(candidate);client=directory/'client.vive'
            if args.candidate:
                sys.path.insert(0,str(ROOT))
                from surface.compiler.core_calls import CoreLibrary
                from surface.compiler.operation_source import probe
                interface=json.loads(run(variant+'-provider-query',[ROOT/'surface/vive','core-api',path,
                    '--core-query','compiled','--lake',lake]))
                if args.public_source:
                    checked=json.loads(run(variant+'-surface-check',[ROOT/'surface/vive','check',source,
                        '--core-library',path,'--core-query','compiled','--lake',lake]))
                    assert checked['private_unit_profile']=='private-nested-operation-continuation' and checked['core_admission']=='not-run'
                    run(variant+'-surface-emit',[ROOT/'surface/vive','emit-core-unit',source,'--entry','finish',
                        '--core-library',path,'--core-query','compiled','--lake',lake,'--output',client,'--map',directory/'source-map.json'])
                    context=json.loads(run(variant+'-surface-context',[sys.executable,ROOT/'surface/tools/context.py',source,
                        '--entry','finish','--format','structured','--core-library',path,'--lake',lake]))
                    contract=context['functions']['finish']
                    assert contract['admission']=='private-nested-operation-continuation' and not contract.get('experimental',False)
                    assert contract['result_fields']==['first','second'] and context['boundaries']['core_admission']=='not-run'
                    report['derived_contracts'][variant]={edge:[f['name'] for f in contract['roles'] if f[edge]] for edge in ('entry','ok','err')}
                else:
                    unit=probe(candidate,CoreLibrary(path,interface,output_directory=directory),source_name='candidate.vive',
                               result_mode='scoped-row' if scoped else 'canonical-row' if row_mode else 'named')
                    emitted,mappings=unit.emit();client.write_text(emitted)
                    (directory/'source-map.json').write_text(json.dumps(mappings,indent=2)+'\n')
                    report['derived_contracts'][variant]={edge:list(unit.plan.boundary.roles(edge)) for edge in ('entry','ok','err')}
            else:
                run(variant+'-surface',[ROOT/'surface/vive','emit-core-unit',source,'--entry','finish',
                    '--core-library',path,'--core-query','compiled','--lake',lake,'--output',client,
                    '--map',directory/'source-map.json'])
            client.write_text(client.read_text()+'\n'+(HERE/'forward.vive.inc').read_text())
            path.write_text(provider+'\n'+(HERE/'driver.vive.inc').read_text())
            run(variant+'-check',[CORE/'.lake/build/bin/vive','check',path])
            reference=json.loads(run(variant+'-reference',[lake,'env','lean','--run',
                ROOT/'surface/tests/results/Reference.lean',path,'fixture_observe','-']))
            expected=expectation(variant,reference=True)
            assert reference==dict(inputs=[],fault=None,**expected)
            report['observations'][variant+'-reference']=reference
            (directory/'generated.c').write_text(run(variant+'-export',[CORE/'.lake/build/bin/nativeC',
                'export',path,'fixture_observe','vive_order_observe'],export=True))
            for profile,flags in PROFILES.items():
                binary=directory/(profile+'.bin')
                run(variant+'-'+profile+'-cc',[cc,'-std=c11',*flags,'-I',CORE/'runtime','-I',directory,
                    HERE/'observer.c','-o',binary])
                observed=json.loads(run(variant+'-'+profile,[binary]))
                expected=expectation(variant)
                assert observed==expected
                report['observations'][variant+'-'+profile]=observed;save()
        assert subprocess.check_output(status,cwd=ROOT,text=True).splitlines()==changes
        assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip()==revision
        mutants=2 if branching else 1;normal=len(variants)-mutants
        report.update(status='passed',normal_reference=normal,normal_native=normal*3,mutant_reference=mutants,mutant_native=mutants*3)
        save();print('PASS:', args.candidate or 'public', f'ordering; {normal} Reference/{normal*3} native; wrong-value controls {mutants}/{mutants*3}; refused outputs untouched')
    except BaseException:
        report['status']='failed';save();raise


if __name__=='__main__':main()
