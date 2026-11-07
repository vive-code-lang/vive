"""Stdlib-only receiver for the independent E05 metering literals."""
import argparse
from copy import deepcopy
import hashlib
import json
from pathlib import Path
import sys
from types import ModuleType

sys.dont_write_bytecode = True
MODEL = 'claude-opus-5-5'
CONDITIONS = ['surface/full','core/full','surface/focused','core/focused']
ENCODINGS = ['cl100k_base','o200k_base']
AUDIT = [
 ('complete-60',60,60,60), ('thinking-already-in-output',60,60,60),
 ('equal-total-category-mismatch',60,60,60), ('boolean-aggregate-input',49,None,60),
 ('float-aggregate-cache-write',47,None,60), ('negative-aggregate-cache-read',43,None,60),
 ('missing-aggregate-output',41,None,60), ('boolean-per-model-output',60,60,None),
 ('float-per-model-input',60,60,None), ('negative-per-model-cache-write',60,60,None),
 ('missing-per-model-cache-read',60,60,None), ('no-model-rows',60,60,None),
 ('canonical-alias',60,60,60), ('mixed-even-zero-other-row',60,60,60),
 ('missing-entire-usage',0,None,60), ('valid-zero-components',30,30,30)]
STATES = ['all-four-before-any-request','pending-is-unknown','orphan-not-free-retry',
 'known-provider-error-retained','known-timeout-retained',
 'partial-unknown-keeps-raw-and-known-subtotal','earlier-success-not-relabelled-on-later-unknown',
 'three-valid-meter-wrong-bodies','three-conditions-not-a-four-condition-result',
 'four-comparable-independent-conditions','visible-not-an-extra-provider-charge',
 'double-finish-not-double-charge','returned-snapshots-are-not-live-state',
 'critical-guards-under-optimized-python']
ADDITIVE = [('wrong-then-accepted-same-condition',2,180),
            ('two-wrong-then-accepted-at-cap',3,240)]


def need(value, message):
    if not value: raise ValueError(message)


def equal(actual, expected, path='value'):
    """Exact types first: True/1/1.0 and None/0 can never compare equal."""
    need(type(actual) is type(expected), f'{path}: type {type(actual).__name__} != {type(expected).__name__}')
    if type(expected) is dict:
        need(set(actual)==set(expected), f'{path}: keys differ')
        for key in expected: equal(actual[key],expected[key],path+'.'+str(key))
    elif type(expected) is list:
        need(len(actual)==len(expected), f'{path}: lengths differ')
        for i,(a,e) in enumerate(zip(actual,expected)): equal(a,e,f'{path}[{i}]')
    else:
        need(actual==expected,f'{path}: {actual!r} != {expected!r}')


def provider(words):
    a,b,c,d=words
    return dict(usage=dict(input_tokens=a,cache_creation_input_tokens=b,cache_read_input_tokens=c,output_tokens=d),
        modelUsage={MODEL:dict(canonicalModel=MODEL,inputTokens=a,cacheCreationInputTokens=b,
                              cacheReadInputTokens=c,outputTokens=d)})


def read_json(raw):
    def pairs(items):
        result={}
        for key,value in items:
            need(key not in result,'duplicate fixture key: '+key); result[key]=value
        return result
    def invalid(value): raise ValueError('nonfinite fixture value: '+value)
    # Deliberate13.0/11.0 must reach the audit as float; do not reject them here.
    return json.loads(raw,object_pairs_hook=pairs,parse_constant=invalid)


def offered(fixture, reference):
    if type(reference) is str:
        need(reference in ('P60','P120'),'unknown provider literal: '+reference)
        return deepcopy(fixture['providers'][reference])
    need(type(reference) is dict,'inline provider must be an object')
    return deepcopy(reference)


def mutations(value, row):
    def parent(path):
        need(type(path) is list and len(path)>0 and all(type(k) is str for k in path),'bad mutation path')
        current=value
        for key in path[:-1]:
            need(type(current) is dict and key in current,'missing mutation parent: '+repr(path))
            current=current[key]
        need(type(current) is dict,'mutation parent is not an object')
        return current,path[-1]
    for change in row.get('set',[]):
        equal(sorted(change),['path','value'],'mutation fields')
        current,key=parent(change['path']); current[key]=deepcopy(change['value'])
    for path in row.get('remove',[]):
        current,key=parent(path); need(key in current,'missing deleted field: '+repr(path)); del current[key]
    return value


def audit_case(module, fixture, row, manual):
    name,known,total,per_model=manual
    need(set(row)<= {'id','provider','set','remove','expected'},name+': unknown audit recipe field')
    value=mutations(offered(fixture,row['provider']),row); original=deepcopy(value)
    result=module.audit(value); equal(value,original,name+'.input-preserved')
    equal(result['raw'],original,name+'.raw')
    for key,expected in row['expected'].items(): equal(result[key],expected,name+'.'+key)
    equal([result['known_token_subtotal'],result['top_level_total'],result['per_model_total']],
          [known,total,per_model],name+'.independent-totals')
    usage=dict(input=11,cache_create=13,cache_read=17,output=19)
    for key,ids in [('input',['boolean-aggregate-input']),('cache_create',['float-aggregate-cache-write']),
                    ('cache_read',['negative-aggregate-cache-read']),('output',['missing-aggregate-output'])]:
        if name in ids: usage[key]=None
    if name=='missing-entire-usage': usage=dict.fromkeys(usage,None)
    if name=='valid-zero-components': usage.update(cache_create=0,cache_read=0)
    equal(result['usage'],usage,name+'.normalized-components')
    equal(result['accounting_complete'],total is not None and per_model is not None,name+'.complete')
    equal(result['differences'],row['expected'].get('differences',{}),name+'.category-differences')
    equal(result['reasons'],row['expected'].get('reasons',[]),name+'.reasons')
    equal(result['requested_model'],MODEL,name+'.requested-model')
    return dict(id=name,input=original,audit=result)


def refuse(module, action, reason, meter=None):
    before=deepcopy(meter.snapshot()) if meter is not None else None
    try: action()
    except module.MeterError as error: equal(str(error),reason,'refusal reason')
    else: raise ValueError('missing MeterError: '+reason)
    if meter is not None: equal(meter.snapshot(),before,'refused operation changed state')
    return reason


def basis(name):
    # Tuples: requests, known subtotal, comparable total, usage complete, accepted.
    table={}
    if name=='pending-is-unknown' or name=='orphan-not-free-retry': table[CONDITIONS[0]]=(1,0,None,False,False)
    elif name in ('known-provider-error-retained','known-timeout-retained','double-finish-not-double-charge'):
        table[CONDITIONS[0]]=(1,60,60,True,False)
    elif name=='partial-unknown-keeps-raw-and-known-subtotal': table[CONDITIONS[0]]=(1,43,None,False,False)
    elif name=='earlier-success-not-relabelled-on-later-unknown':
        table={CONDITIONS[0]:(1,60,60,True,True),CONDITIONS[1]:(1,0,None,False,False)}
    elif name=='three-valid-meter-wrong-bodies': table[CONDITIONS[0]]=(3,180,180,True,False)
    elif name in ('wrong-then-accepted-same-condition','two-wrong-then-accepted-at-cap'):
        _,requests,total=next(row for row in ADDITIVE if row[0]==name)
        table[CONDITIONS[0]]=(requests,total,total,True,True)
    elif name in ('three-conditions-not-a-four-condition-result','four-comparable-independent-conditions'):
        table={CONDITIONS[0]:(1,60,60,True,True),CONDITIONS[1]:(1,120,120,True,True),
               CONDITIONS[2]:(1,60,60,True,True)}
        if name=='four-comparable-independent-conditions': table[CONDITIONS[3]]=(1,120,120,True,True)
    elif name in ('visible-not-an-extra-provider-charge','returned-snapshots-are-not-live-state'):
        table[CONDITIONS[0]]=(1,60,60,True,True)
    return {condition:table.get(condition,(0,0,None,False,False)) for condition in CONDITIONS}


def summary_basis(summary, name):
    equal(sorted(summary['conditions']),sorted(CONDITIONS),name+'.all-four-conditions')
    for condition,(requests,known,total,complete,accepted) in basis(name).items():
        row=summary['conditions'][condition]
        equal([row[k] for k in ('requests','known_provider_token_subtotal','provider_tokens','usage_complete','accepted')],
              [requests,known,total,complete,accepted],name+'.'+condition+'.manual-basis')
        equal(row['tokens_per_accepted_task'],total if accepted and complete else None,name+'.'+condition+'.accepted-denominator')
        visible_known = name in ('visible-not-an-extra-provider-charge','returned-snapshots-are-not-live-state') and condition==CONDITIONS[0]
        for encoding,count in zip(ENCODINGS,(100,120)):
            equal(row['visible'][encoding],dict(known_tokens=count if visible_known else 0,complete=visible_known),
                  name+'.'+condition+'.visible.'+encoding)


def expected_summary(summary, expected, selected):
    condition=expected.get('condition',selected); row=summary['conditions'][condition]
    for key,value in expected.items():
        if key in ('requests','comparison_ready','ratios'): actual=summary[key]
        elif key=='condition': actual=condition
        elif key=='planned_conditions': actual=len(summary['conditions'])
        elif key=='halt_reason': actual=summary['halted']['reason']
        elif key=='all_ratios':
            for ratio in summary['ratios'].values(): equal(ratio,value,'all ratios')
            continue
        elif key.startswith('each_'):
            for current in summary['conditions'].values(): equal(current[key[5:]],value,key)
            continue
        elif key in ('visible_cl100k','visible_o200k'):
            actual=row['visible']['cl100k_base' if key=='visible_cl100k' else 'o200k_base']['known_tokens']
        elif any(key.startswith(c+'_') for c in CONDITIONS):
            c=next(c for c in CONDITIONS if key.startswith(c+'_')); actual=summary['conditions'][c][key[len(c)+1:]]
        else:
            need(key in row,'unknown state expectation field: '+key); actual=row[key]
        equal(actual,value,'summary.'+key)


def copy_control(module, fixture):
    meter=module.Meter(); original=offered(fixture,'P60')
    started=meter.begin(CONDITIONS[0],'copy')
    started['conditions'][CONDITIONS[0]][0]['audit']={'forged':True}; started['conditions'][CONDITIONS[1]].append({'forged':True})
    equal(meter.snapshot()['conditions'][CONDITIONS[0]][0]['audit'],None,'begin return alias')
    equal(meter.snapshot()['conditions'][CONDITIONS[1]],[],'begin other row alias')
    visible={'cl100k_base':100,'o200k_base':120}
    finished=meter.finish(CONDITIONS[0],'copy',original,accepted=True,visible=visible)
    original['usage']['input_tokens']=999; original['modelUsage'][MODEL]['outputTokens']=888
    visible['cl100k_base']=777
    finished['conditions'][CONDITIONS[0]][0]['audit']['raw']['usage']['input_tokens']=444
    finished['conditions'][CONDITIONS[0]][0]['audit']['usage']['output']=None
    finished['conditions'][CONDITIONS[0]][0]['accepted']=False
    returned=meter.snapshot(); returned['conditions'][CONDITIONS[0]].clear(); returned['halted']={'forged':True}
    returned_summary=meter.summary(); returned_summary['conditions'][CONDITIONS[0]]['provider_tokens']=12345
    returned_summary['ratios'].clear()
    snapshot=meter.snapshot(); attempt=snapshot['conditions'][CONDITIONS[0]][0]
    equal(attempt['audit']['raw'],fixture['providers']['P60'],'stored raw provider alias')
    equal(attempt['audit']['usage'],dict(input=11,cache_create=13,cache_read=17,output=19),'stored normalized alias')
    equal(attempt['accepted'],True,'stored acceptance alias')
    equal(attempt['visible']['counts'],{'cl100k_base':100,'o200k_base':120},'visible argument alias')
    equal(attempt['visible']['raw'],{'cl100k_base':100,'o200k_base':120},'visible raw argument alias')
    equal(snapshot['halted'],None,'snapshot halt alias')
    # Standalone audit raw retention is independently copied too.
    p=offered(fixture,'P60'); checked=module.audit(p); p['usage']['output_tokens']=222
    equal(checked['raw'],fixture['providers']['P60'],'standalone raw audit alias')
    return meter,dict(copy_snapshot=snapshot,audit_copy=checked)


def guard_control(module, fixture):
    checks=[]
    for limit in (True,0,4,1.0): checks.append(refuse(module,lambda:module.Meter(limit),'request-limit'))
    meter=module.Meter()
    for condition in ('invalid',True): checks.append(refuse(module,lambda:meter.begin(condition,'a'),'condition',meter))
    for request_id in ('',False,257*'x'): checks.append(refuse(module,lambda:meter.begin(CONDITIONS[0],request_id),'request-id',meter))
    meter.begin(CONDITIONS[0],'dup'); meter.finish(CONDITIONS[0],'dup',offered(fixture,'P60'))
    checks.append(refuse(module,lambda:meter.begin(CONDITIONS[1],'dup'),'duplicate-request',meter))
    checks.append(refuse(module,lambda:meter.finish(CONDITIONS[0],'dup',offered(fixture,'P60')),'not-pending',meter))
    capped=module.Meter()
    for request_id in ('a','b','c'):
        capped.begin(CONDITIONS[0],request_id); capped.finish(CONDITIONS[0],request_id,offered(fixture,'P60'))
    checks.append(refuse(module,lambda:capped.begin(CONDITIONS[0],'d'),'request-cap',capped))
    equal(capped.summary()['conditions'][CONDITIONS[0]]['provider_tokens'],180,'cap retained180')
    accepted=module.Meter(); accepted.begin(CONDITIONS[0],'ok')
    accepted.finish(CONDITIONS[0],'ok',offered(fixture,'P60'),accepted=True)
    checks.append(refuse(module,lambda:accepted.begin(CONDITIONS[0],'more'),'already-accepted',accepted))
    pending=module.Meter(); pending.begin(CONDITIONS[0],'bad')
    checks.append(refuse(module,lambda:pending.finish(CONDITIONS[0],'bad',offered(fixture,'P60'),outcome='timeout',accepted=True),
                         'failed-request-cannot-accept',pending))
    checks.append(refuse(module,lambda:pending.finish(CONDITIONS[0],'bad',offered(fixture,'P60'),accepted=1),
                         'outcome-or-accepted',pending))
    equal(pending.summary()['conditions'][CONDITIONS[0]]['provider_tokens'],None,'invalid finish invented usage')
    return dict(refusals=checks,capped=capped.summary(),accepted=accepted.summary(),pending=pending.snapshot())


def state_case(module, fixture, row):
    name=row['id']
    if name=='critical-guards-under-optimized-python': return dict(id=name,guards=guard_control(module,fixture))
    if name=='returned-snapshots-are-not-live-state':
        meter,detail=copy_control(module,fixture)
    else:
        meter=module.Meter(); detail={}; steps=deepcopy(row.get('steps',[]))
        if 'complete' in row:
            for i,value in enumerate(row['complete']):
                request_id='complete-'+str(i)
                steps.extend([dict(op='begin',condition=value['condition'],id=request_id),
                    dict(op='finish',condition=value['condition'],id=request_id,provider=value['provider'],accepted=True)])
        if 'repeat' in row:
            equal(row['repeat'],3,'repeat count'); equal(row['request_ids'],['a','b','c'],'repeat ids')
            for request_id in row['request_ids']:
                steps.extend([dict(op='begin',condition=row['condition'],id=request_id),
                    dict(op='finish',condition=row['condition'],id=request_id,**deepcopy(row['finish']))])
        for step in steps:
            if step['op']=='begin': meter.begin(step['condition'],step['id'])
            else:
                equal(step['op'],'finish','unknown state operation')
                p=offered(fixture,step['provider']); before=deepcopy(p)
                result=meter.finish(step['condition'],step['id'],p,outcome=step.get('outcome','submitted'),
                                    accepted=step.get('accepted',False),visible=step.get('visible'))
                equal(p,before,name+'.finish mutated offered provider')
                equal(result['conditions'][step['condition']][-1]['audit']['raw'],before,name+'.retained exact raw')
        condition=row.get('condition',steps[0]['condition'] if steps else CONDITIONS[0])
        if 'next_begin_refusal' in row:
            refuse(module,lambda:meter.begin(CONDITIONS[1],'next'),row['next_begin_refusal'],meter)
        if 'fourth_begin_refusal' in row:
            refuse(module,lambda:meter.begin(condition,'d'),row['fourth_begin_refusal'],meter)
        if 'second_finish_refusal' in row:
            refuse(module,lambda:meter.finish(condition,'a',offered(fixture,'P60')),row['second_finish_refusal'],meter)
        if 'after_accepted_begin_refusal' in row:
            refuse(module,lambda:meter.begin(condition,'after-success'),row['after_accepted_begin_refusal'],meter)
        if 'expected' in row: expected_summary(meter.summary(),row['expected'],condition)
    summary=meter.summary(); summary_basis(summary,name)
    if name!='four-comparable-independent-conditions':
        equal(summary['comparison_ready'],False,name+'.not-ready')
        for ratio in summary['ratios'].values(): equal(ratio,None,name+'.ratio undefined')
    return dict(id=name,snapshot=meter.snapshot(),summary=summary,**detail)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--meter',type=Path,default=Path(__file__).with_name('meter.py'))
    parser.add_argument('--controls',type=Path,default=Path(__file__).with_name('meter-controls.json'))
    parser.add_argument('--additive-controls',type=Path,required=True)
    args=parser.parse_args()
    report=dict(schema='E05-meter-controls/1',status='running',mode='optimized' if sys.flags.optimize else 'normal',
                audit_controls=[],state_controls=[],additive_state_controls=[],first_failure=None,model_requests=0)
    active='fixtures'
    try:
        need(sys.flags.optimize in (0,1),'normal or one -O only')
        meter_raw=args.meter.read_bytes(); fixture_raw=args.controls.read_bytes(); fixture=read_json(fixture_raw)
        additive_raw=args.additive_controls.read_bytes(); additive=read_json(additive_raw)
        report['inputs']=[dict(path=str(path.resolve()),bytes=len(raw),blob=hashlib.sha1(
            b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()) for path,raw in
            ((args.meter,meter_raw),(args.controls,fixture_raw),(args.additive_controls,additive_raw))]
        equal(fixture['schema'],'e05-metering-independent-literals/1','fixture schema')
        equal(fixture['model'],MODEL,'fixture model'); equal(fixture['conditions'],CONDITIONS,'planned conditions')
        equal(fixture['providers'],{'P60':provider([11,13,17,19]),'P120':provider([22,26,34,38])},'independent P60/P120 inputs')
        equal([r['id'] for r in fixture['audit_controls']],[r[0] for r in AUDIT],'exact16 audit recipes')
        equal([r['id'] for r in fixture['state_controls']],STATES,'exact14 state recipes')
        equal(additive['schema'],'e05-metering-additive-literals/1','additive fixture schema')
        equal(additive['model'],MODEL,'additive model'); equal(additive['conditions'],CONDITIONS,'additive conditions')
        equal([r['id'] for r in additive['state_controls']],[r[0] for r in ADDITIVE],'exact2 additive recipes')
        active='receiver-type-controls'
        # Receiver self-controls ensure Python's bool/int equality cannot weaken tests.
        for a,b in ((True,1),(13.0,13),(None,0)):
            try: equal(a,b,'receiver type control')
            except ValueError: pass
            else: raise ValueError('receiver accepted different scalar types')
        active='meter-source-load'
        module=ModuleType('_e05_meter_controlled_source'); module.__file__=str(args.meter)
        exec(compile(meter_raw,str(args.meter),'exec',dont_inherit=True,optimize=sys.flags.optimize),module.__dict__)
        equal(module.MODEL,MODEL,'meter model'); equal(list(module.CONDITIONS),CONDITIONS,'meter conditions')
        for row,manual in zip(fixture['audit_controls'],AUDIT):
            active=row['id']; report['audit_controls'].append(audit_case(module,fixture,row,manual))
        for row in fixture['state_controls']:
            active=row['id']; report['state_controls'].append(state_case(module,fixture,row))
        equal([len(report['audit_controls']),len(report['state_controls'])],[16,14],'all primary controls complete')
        for row in additive['state_controls']:
            active=row['id']; report['additive_state_controls'].append(state_case(module,fixture,row))
        equal(len(report['additive_state_controls']),2,'all additive controls complete')
        report['status']='passed-E05-meter-controls-with-additive'
    except BaseException as error:
        report.update(status='failed-E05-meter-controls',first_failure=dict(case=active,type=type(error).__name__,message=str(error)))
    print(json.dumps(report,indent=2,allow_nan=False))
    return 0 if report['status']=='passed-E05-meter-controls-with-additive' else 1


if __name__=='__main__': raise SystemExit(main())
