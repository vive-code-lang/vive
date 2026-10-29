"""Independent native ordering and unchanged refusal-output evidence."""
import json
import re
from pathlib import Path

from surface.tests.operations.retire.evidence import commands, passed
from .check import HERE, PROFILES, ENVIRONMENT


def validate(record, *, candidate=None, public_source=False):
    assert record['status']=='passed' and not record['working_changes']
    assert re.fullmatch('[0-9a-f]{40}',record['source_revision'])
    assert record['source_revision']==record['core_tools_built_from']
    scoped=candidate=='scoped-branches'
    if public_source:assert scoped and record['entry_route']=='normal public CLI'
    else:assert 'entry_route' not in record
    row_mode=candidate in ('row','row-branches','scoped-branches')
    branching=candidate in ('row-branches','scoped-branches')
    variants=['baseline','permuted','wrong-values','refused']
    if candidate=='row':variants.append('crossing-rename')
    if branching:variants+=['child-refused','child-permuted','wrong-child-values']
    row_cases=json.loads((HERE.parent/'row/cases.json').read_text()) if row_mode else None
    if candidate:
        assert candidate in ('named','membership','row','row-branches','scoped-branches') and record['candidate']==candidate
        assert record['scope']==('public CLI provider-scoped result row' if public_source else
                                 'isolated provider-scoped result row; public loader unchanged' if scoped else
                                 'isolated canonical result row; public loader unchanged' if row_mode else
                                 'isolated named-result compatibility candidate; public loader unchanged')
        assert set(record['derived_contracts'])==set(variants)
        for variant,value in record['derived_contracts'].items():
            output=['second','zeta'] if variant=='crossing-rename' else ['first','second']
            assert value==dict(entry=['slot','ready'],ok=['slot',*output],err=['slot'])
    else:
        assert 'candidate' not in record
        assert record['scope']=='existing public role-membership return ordering; no positional candidate admission'
    assert record['environment']==ENVIRONMENT
    corpus=json.loads((HERE/'cases.json').read_text())
    receipts=commands(record,'label');wanted=set();observed=set()

    def row(label,argv):
        wanted.add(label);value=receipts[label];passed(value);assert value['argv']==argv;return value

    cc=receipts['clang-version']['argv'][0]
    assert 'clang version' in row('clang-version',[cc,'--version'])['stdout'].lower()
    for variant in variants:
        directory='$RUNS/'+variant;path=directory+'/protocol.vive';client=directory+'/client.vive'
        if candidate:
            query=row(variant+'-provider-query',['$VIVE_ROOT/surface/vive','core-api',path,
                '--core-query','compiled','--lake','$LAKE'])
            procs=json.loads(query['stdout'])['procedures']
            close=next(p for p in procs if p['name']=='close_ready')
            assert [(f['name'],f['entry'],f['ok'],f['err']) for f in close['formals']]==[
                ('slot',True,True,True),('ready',True,False,False)]
            if branching:
                choice=next(p for p in procs if p['name']=='fixture_choice')
                assert choice==dict(name='fixture_choice',params=[],keyParams=[],orderParams=[],formals=[
                    dict(name='slot',ty={'kind':'slice','element':{'kind':'word'}},entry=True,ok=True,err=True,loanFrom=None)])
            if public_source:
                authored=directory+'/legacy.vive'
                checked=row(variant+'-surface-check',['$VIVE_ROOT/surface/vive','check',authored,
                    '--core-library',path,'--core-query','compiled','--lake','$LAKE'])
                checked=json.loads(checked['stdout'])
                assert checked['private_unit_profile']=='private-nested-operation-continuation' and checked['core_admission']=='not-run'
                emitted=row(variant+'-surface-emit',['$VIVE_ROOT/surface/vive','emit-core-unit',authored,'--entry','finish',
                    '--core-library',path,'--core-query','compiled','--lake','$LAKE','--output',client,'--map',directory+'/source-map.json'])
                assert emitted['stdout']==''
                python=receipts[variant+'-surface-context']['argv'][0]
                assert re.fullmatch(r'python(?:\d+(?:\.\d+)*)?',Path(python).name)
                context=row(variant+'-surface-context',[python,'$VIVE_ROOT/surface/tools/context.py',authored,
                    '--entry','finish','--format','structured','--core-library',path,'--lake','$LAKE'])
                context=json.loads(context['stdout']);contract=context['functions']['finish']
                assert contract['admission']=='private-nested-operation-continuation' and not contract.get('experimental',False)
                assert contract['result_fields']==['first','second'] and not contract['public']
                assert context['boundaries']['core_admission']=='not-run'
                assert {edge:[f['name'] for f in contract['roles'] if f[edge]] for edge in ('entry','ok','err')}==record['derived_contracts'][variant]
        else:
            emission=row(variant+'-surface',['$VIVE_ROOT/surface/vive','emit-core-unit',directory+'/legacy.vive',
                '--entry','finish','--core-library',path,'--core-query','compiled','--lake','$LAKE',
                '--output',client,'--map',directory+'/source-map.json'])
            # Public CLI writes source/map files; actual artifacts are admitted below.
            assert emission['stdout']==''
        row(variant+'-check',['$VIVE_ROOT/core/.lake/build/bin/vive','check',path])
        label=variant+'-reference';observed.add(label)
        reference=row(label,['$LAKE','env','lean','--run','$VIVE_ROOT/surface/tests/results/Reference.lean',
                             path,'fixture_observe','-'])
        expected=(corpus['reference_refusal'] if variant=='refused' else
                  corpus['admitted_wrong_policy']['observed'] if variant=='wrong-values' else corpus['ordinary_success'])
        if variant=='crossing-rename':expected=dict(ok=True,words=row_cases['crossing_words'])
        if branching and variant!='refused':
            key={'wrong-values':'wrong_success_words','child-refused':'child_refusal_words',
                 'child-permuted':'child_refusal_words','wrong-child-values':'wrong_child_words'}.get(variant,'success_words')
            expected=dict(ok=True,words=row_cases['distinct_branches'][key])
        assert json.loads(reference['stdout'])==record['observations'][label]==dict(inputs=[],fault=None,**expected)
        export=row(variant+'-export',['$VIVE_ROOT/core/.lake/build/bin/nativeC','export',path,
                                      'fixture_observe','vive_order_observe'])
        assert export['stdout']=='Generated C remains outside Git.' and export['stdout_bytes']>0
        for profile,flags in PROFILES.items():
            binary=directory+'/'+profile+'.bin'
            row(variant+'-'+profile+'-cc',[cc,'-std=c11',*flags,'-I','$VIVE_ROOT/core/runtime','-I',directory,
                '$VIVE_ROOT/surface/tests/operations/settlement/nested/source/ordering/observer.c','-o',binary])
            label=variant+'-'+profile;observed.add(label)
            native=row(label,[binary])
            native_expected=corpus['ordinary_refusal'] if variant=='refused' else expected
            assert json.loads(native['stdout'])==record['observations'][label]==native_expected
    assert set(receipts)==wanted and set(record['observations'])==observed
    counts=[5,15,2,6] if branching else [4,12,1,3] if candidate=='row' else [3,9,1,3]
    assert [record[k] for k in ('normal_reference','normal_native','mutant_reference','mutant_native')]==counts
