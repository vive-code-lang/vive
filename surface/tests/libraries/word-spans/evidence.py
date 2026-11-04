"""Validate finite Core receipts without turning prospective Source into evidence."""
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent


def require(condition, message):
    if not condition:
        raise ValueError(message)


def same(actual, expected, message):
    require(json.dumps(actual, sort_keys=True) == json.dumps(expected, sort_keys=True), message)


def validate(data):
    require(data['status'] == 'passed-core-only', 'not a complete Core-only receipt')
    same([data['source_execution'], data['native_execution']], [False, False], 'Source/native scope changed')
    commands = {r['label']: r for r in data['commands']}
    require(len(commands) == len(data['commands']) == 5, 'missing or duplicate command')
    require(set(commands) == {'provider.vive-admit', 'error-observer.vive-admit',
                             'provider-declarations', 'core-reference', 'adapter-reference'}, 'wrong command set')
    for row in commands.values():
        same(row['returncode'], 0, 'failed command')
        require(not row['stderr'] and 'outcome' not in row, 'incomplete command')
    for label in ('provider.vive-admit', 'error-observer.vive-admit'):
        require(commands[label]['stdout'].startswith('checked '), 'missing Core admission')
    cases = json.loads((HERE/'behavior.json').read_text())['cases']
    corrections = json.loads((HERE/'observation-corrections.json').read_text())['corrections']
    by_id = {r['id']: r for r in cases}
    require(len(by_id) == len(cases) == 43, 'wrong behavior corpus')
    projected = {r['case']: r for r in corrections}
    require(len(projected) == len(corrections) == 5, 'wrong observation projection')
    for id, correction in projected.items():
        same(by_id[id]['core'], correction['original_core'], 'projection changed original observation')
    subjects = {r['subject']: r for r in data['observations']}
    require(len(subjects) == len(data['observations']) == 2 and set(subjects) == {'core','adapter'}, 'wrong observation subjects')
    rows = {'core': cases, 'adapter': [dict(by_id[c['case']], procedure='observe_error', inputs=[]) for c in corrections]}
    answers = {'core': [projected[r['id']]['host_core'] if r['id'] in projected else r['core'] for r in cases],
               'adapter': [r['adapter_core'] for r in corrections]}
    for label in ('core', 'adapter'):
        record = subjects[label]
        same(record['inputs'], rows[label], 'changed frozen input/oracle')
        expected = []
        for row, result in zip(rows[label], answers[label]):
            fault = result['fault']
            message = ("$VIVE_ROOT/surface/tests/libraries/word-spans/provider.vive:"+str(fault['line'])+
                       ": fault in procedure '"+fault['procedure']+"'") if fault else None
            expected.append(dict(id=row['id'], ok=result['ok'], words=result['words'], fault=message,
                allocations=0, owners_created=0, owners_released=[], elements_held=0, byte_regions=[]))
        same(record['expected'], expected, 'changed expected Core answer')
        same(record['actual'], expected, 'wrong actual Core answer')
        same(json.loads(commands[label+'-reference']['stdout']), expected, 'raw observer/summary mismatch')
    declarations = data['declarations']
    same(json.loads(commands['provider-declarations']['stdout']), declarations, 'query/metadata mismatch')
    names = ('read_at', 'count_words', 'retry_cap')
    for name in names:
        procs = [p for p in declarations['procedures'] if p['name'] == name]
        require(len(procs) == 1, 'wrong Core procedure identity')
        views = [f for f in procs[0]['formals'] if f['ty'] != {'kind':'word'}]
        require(len(views) == 1, 'wrong Core readonly shape')
        view, = views
        same(view['ty'], {'kind':'span'}, 'carrier kind erased')
        same([view[k] for k in ('entry','ok','err')], [True,True,True], 'span exits changed')
        require(view.get('loanFrom') is None, 'returned loan origin erased')
    same(data['byte_binding_refusals'], [dict(procedure=name,
        error=name+': byte input must retain its unborrowed read-only root on both exits') for name in names],
        'byte authority control changed')
    same([data['provider_admissions'], data['core_reference_observations'], data['adapter_reference_observations']],
         [2,43,5], 'reported totals disagree')
    return dict(core=43, adapter=5, byte_binding_refusals=3, source=False, native=False)
