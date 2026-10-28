"""Validate retained public-outcome evidence against the independent contracts."""
import hashlib
import json
from pathlib import Path

from surface.tests.public_outcome_fixtures import CORPUS, HERE, wanted

SOURCE = '8e9c8718ed81f64410705777708f01b28f0ef3c6'
TREE = '65047db9ac979a8bbf32afddc5cbe0ad645ff3a7'
TOOLS = '06a1e9405e32c09674f19a0f381256aa54e393f4'


def require(condition, message):
    if not condition:
        raise ValueError('public-outcome evidence: '+message)


def expected_api(entry):
    outcome = {'Result':['contracts.N','contracts.E']}
    report = 'contracts.Report'
    signatures = {
        'identity':([['report',report]],report), 'result':([['value',outcome]],report),
        'copied':([['report',report]],report), 'read':([['report',report]],'contracts.N'),
        'pick':([['left',outcome],['right',outcome],['flag','Bool']],outcome),
        'sequence':([['first',report],['second',outcome],['marker','contracts.N']],report),
        'signal':([['value','contracts.Signal']],'contracts.Signal'),
        'forward':([['result',outcome]],report),
        'wrapper':([['value','contracts.N'],['error','contracts.E'],['refuse','Bool']],report),
        'constant':([['report',report]],'contracts.N'),
    }
    parameters, result = signatures[entry]
    contract = dict(profile='scalar-0', module='entry',
        domains={} if entry=='signal' else {'contracts.E':[0,3],'contracts.N':[0,7]},
        functions={entry:dict(parameters=parameters,result=result)})
    if entry=='signal':
        contract['sums']={'contracts.Signal':[['Start',[]],['Stop',[]]]}
    elif entry!='pick':
        contract['sums']={report:[['Empty',[]],['Value',['contracts.N']],
            ['Pair',['contracts.E','contracts.E']],['Detail',['contracts.N','contracts.E','Bool']]]}
    return dict(contract,fingerprint=hashlib.sha256(json.dumps(
        contract,sort_keys=True,separators=(',',':')).encode()).hexdigest())


def validate(evidence, *, source=SOURCE, tree=TREE, tools=TOOLS, original_attempts=True):
    require(evidence['status']=='passed','not passed')
    require(evidence['execution_source']==source and evidence['core_tools_built_from']==tools,'wrong source/tool pin')
    require(evidence['promotion_correction']=='8e9c8718','promotion correction missing')
    require(set(evidence['runs'])=={'clang','gcc'},'both compilers required')
    refusals=json.loads((HERE/'rejections.json').read_text())['cases']
    promotions=json.loads((HERE/'promotions.json').read_text())['cases']
    lookup={case['id']:case for case in CORPUS['cases']}
    for compiler,run in evidence['runs'].items():
        require(run['status']=='passed' and run['core_tools_built_from']==tools,compiler+' failed/stale')
        require(run['source_state_start']==run['source_state_end']==dict(commit=source,tree=tree),'dirty/mixed source')
        require(run['reference_count']==182 and run['native_count']==546,'incomplete count')
        require(run['apis']=={entry:expected_api(entry) for entry in CORPUS['dimensions']},'public API closure')
        rows=run['runs']; require(len(rows)==20,'missing/duplicate source groups')
        require({row['id'] for row in rows}=={strategy+'-'+entry for strategy in ('inline','shared')
                                          for entry in CORPUS['dimensions']},'source group coverage')
        for row in rows:
            entry=row['id'].split('-',1)[1]
            cases=[case for case in CORPUS['cases'] if case['entry']==entry]
            require(row['dimensions']==CORPUS['dimensions'][entry],'changed physical dimensions')
            require(row['case_ids']==[case['id'] for case in cases],'case coverage/order')
            check_rows(row,[wanted(case) for case in cases])
        rows=run['promotions']; require(len(rows)==8,'promotion group count')
        require({row['id'] for row in rows}=={f'{strategy}-promotion-{i}' for strategy in ('inline','shared')
                                          for i in range(4)},'promotion coverage')
        for row in rows:
            case=promotions[int(row['id'].rsplit('-',1)[1])]
            require(row['original']==case,'promotion contract altered')
            require(row['dimensions']==[case['arity'],case['width']],'promotion dimensions')
            require(row['case_ids']==list(map(str,range(len(case['observations'])))),'promotion case coverage')
            expected=[dict(inputs=inputs,ok=words is not None,words=[] if words is None else words,fault=None)
                      for inputs,words in case['observations']]
            check_rows(row,expected)
        require(len(run['refusals'])==11,'refusal count')
        require([row['id'] for row in run['refusals']]==[case['id'] for case in refusals],'refusal coverage')
        for row,case in zip(run['refusals'],refusals):
            diagnostic=row['diagnostic']
            require(diagnostic['code']==case['diagnostic'] and diagnostic.get('source')==case['origin'],
                    'wrong refusal contract')
            require(diagnostic['line']>0 and diagnostic['column']>0,'unlocated refusal')
        require([row['command'] for row in run['standalone']]==['run','build','emit-core'],'standalone coverage')
        require(all(row['diagnostic']['code']=='S_UNSUPPORTED' for row in run['standalone']),'standalone exclusion')
        mutations={'missing-tag-guard':('constant-unused-bad-tag',[7]),
                   'missing-padding-guard':('identity-empty-pad-one',[0,1,0,0]),
                   'swapped-outcomes':('pick-left-same-contract',[1,3])}
        require(len(run['controls'])==6 and {row['id'] for row in run['controls']}==
                {strategy+'-'+name for strategy in ('inline','shared') for name in mutations},'mutation coverage')
        for row in run['controls']:
            name=row['id'].split('-',1)[1]; ident,words=mutations[name]; case=lookup[ident]
            wrong=dict(inputs=case['inputs'],ok=True,words=words,fault=None)
            require(row['case']==ident and row['admitted'] is True and row['detected'] is True,'mutation admission')
            require(row['reference']==row['native']==wrong and row['expected']==wanted(case)
                    and wrong!=wanted(case),'mutation does not witness wrong behavior')
        commands=run['commands']; require(len(commands)==396,'command record count')
        expected_failures={case['id'] for case in refusals}|{'standalone-'+name for name in ('run','build','emit-core')}
        for command in commands:
            require(command['exit_code']==(2 if command['label'] in expected_failures else 0),'failed command')
        batches=[row for row in commands if row['label'].endswith('-sanitized')]
        require(len(batches)==28 and all(row['stderr_bytes']==0 for row in batches),'sanitizer execution stderr')
        if original_attempts:
            initial=evidence['initial_attempts'][compiler]
            require(initial['status']=='failed' and initial['completed_main_groups']==10
                    and initial['completed_promotion_groups']==3,'initial failure erased')
            require(initial['failing_reference'][0]==dict(inputs=[2,1,3],ok=False,words=[],fault=None),
                    'initial domain refusal changed')
    return dict(reference_per_compiler=182,native_per_compiler=546,
                admitted_mutations_per_compiler=6,empty_sanitizer_batches=56)


def check_rows(row, expected):
    require(row['reference']==expected,'Reference disagrees with literal oracle')
    require(set(row['native'])=={'O0','O2','sanitized'},'native profile coverage')
    require(all(observed==expected for observed in row['native'].values()),'native disagrees with literal oracle')
