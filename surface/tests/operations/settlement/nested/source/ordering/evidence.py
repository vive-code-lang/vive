"""Independent native ordering and unchanged refusal-output evidence."""
import json
import re

from surface.tests.operations.retire.evidence import commands, passed
from .check import HERE, PROFILES, ENVIRONMENT


def validate(record, *, candidate=None):
    assert record['status']=='passed' and not record['working_changes']
    assert re.fullmatch('[0-9a-f]{40}',record['source_revision'])
    assert record['source_revision']==record['core_tools_built_from']
    if candidate:
        assert candidate in ('named','membership') and record['candidate']==candidate
        assert record['scope']=='isolated named-result compatibility candidate; public loader unchanged'
        assert set(record['derived_contracts'])=={'baseline','permuted','wrong-values','refused'}
        for value in record['derived_contracts'].values():
            assert value==dict(entry=['slot','ready'],ok=['slot','first','second'],err=['slot'])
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
    for variant in ('baseline','permuted','wrong-values','refused'):
        directory='$RUNS/'+variant;path=directory+'/protocol.vive';client=directory+'/client.vive'
        if candidate:
            query=row(variant+'-provider-query',['$VIVE_ROOT/surface/vive','core-api',path,
                '--core-query','compiled','--lake','$LAKE'])
            procs=json.loads(query['stdout'])['procedures']
            close=next(p for p in procs if p['name']=='close_ready')
            assert [(f['name'],f['entry'],f['ok'],f['err']) for f in close['formals']]==[
                ('slot',True,True,True),('ready',True,False,False)]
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
            expected=(corpus['ordinary_refusal'] if variant=='refused' else
                      corpus['admitted_wrong_policy']['observed'] if variant=='wrong-values' else corpus['ordinary_success'])
            assert json.loads(native['stdout'])==record['observations'][label]==expected
    assert set(receipts)==wanted and set(record['observations'])==observed
    assert [record[k] for k in ('normal_reference','normal_native','mutant_reference','mutant_native')]==[3,9,1,3]
