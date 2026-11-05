"""Validate literal Core host receipts without promoting them into Source evidence."""
import json
from pathlib import Path
import re
from .check_core import check_declaration, host_order, host_index, text_regions

HERE = Path(__file__).resolve().parent


def require(condition, message):
    if not condition:
        raise ValueError(message)


def same(actual, expected, message):
    require(json.dumps(actual,sort_keys=True)==json.dumps(expected,sort_keys=True),message)


def validate(data):
    require(data['status']=='passed-Core-host-controls-only','not a complete Core-only host receipt')
    for key in ('source_revision','core_tools_built_from'):
        require(type(data.get(key)) is str and re.fullmatch(r'[0-9a-f]{40}',data[key]) is not None,
                'missing immutable Git revision: '+key)
    require(data['source_execution'] is False and data['native_execution'] is False,'Core evidence scope expanded')
    commands={c['label']:c for c in data['commands']}
    required={'lean-version',*[name+suffix for name in ('ordering','provider','capture')
                              for suffix in ('-admit','-declarations','-reference')]}
    require(len(commands)==len(data['commands'])==10 and set(commands)==required,'missing/duplicate Core host command')
    for label,c in commands.items():
        require(type(c.get('argv')) is list and all(type(x) is str for x in c['argv']) and
                type(c.get('stdout')) is str and type(c.get('stderr')) is str,'malformed command streams/arguments')
        require(c.get('returncode')==0 and type(c['returncode']) is int and
                not c['stderr'] and 'outcome' not in c,'failed/unfinished Core host command')
        if label.endswith('-admit'):
            require(c['stdout'].startswith('checked '),'missing actual Core admission')
    subjects={s['name']:s for s in data['subjects']}
    require(len(subjects)==len(data['subjects'])==3 and set(subjects)=={'ordering','provider','capture'},'missing/duplicate host subject')
    behavior=json.loads((HERE/'behavior.json').read_text());controls=json.loads((HERE/'provider-cases.json').read_text())
    require(len(behavior['cases'])==36 and len(controls['cases'])==12,'changed host contract')
    for name in ('ordering','provider','capture'):
        subject=subjects[name]
        same(json.loads(commands[name+'-declarations']['stdout']),subject['declarations'],'query/metadata mismatch')
        names=['ordering_host'] if name=='ordering' else [p['name'] for p in controls['procedures']]
        for proc in names:
            try:
                check_declaration(subject['declarations'],('capture_'+proc) if name=='capture' else proc,
                                  capture=name=='capture',ordering=name=='ordering')
            except RuntimeError as error:
                raise ValueError(str(error)) from error
        cases=behavior['cases'] if name=='ordering' else controls['cases']
        rows=[];expected=[]
        for case in cases:
            inputs=[host_order(case['order'])]
            if name=='ordering':
                inputs.append(host_index(case['index']));procedure='ordering_host'
                result=dict(ok=case['expected']['ok'],words=[case['expected']['code']])
            else:
                procedure=('capture_' if name=='capture' else '')+case['procedure']
                result=case['checked_capture' if name=='capture' else 'public_host']
            rows.append(dict(id=case['id'],procedure=procedure,inputs=inputs))
            expected.append(dict(id=case['id'],**result,fault=None,allocations=0,owners_created=0,
                                 owners_released=[],elements_held=0,byte_regions=text_regions(inputs)))
        same(subject['inputs'],rows,'changed literal host inputs')
        same(subject['expected'],expected,'changed literal host answer')
        same(subject['actual'],expected,'wrong actual host answer')
        same(json.loads(commands[name+'-reference']['stdout']),expected,'raw host observation/summary mismatch')
    same([data['provider_admissions'],data['reference_observations']],[3,60],'Core host counters disagree')
    return dict(ordering=36,direct=12,capture=12,source=False,native=False)
