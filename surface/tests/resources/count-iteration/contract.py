"""Independent frozen R1 inputs, public codecs and observer expectations.

This module never loads the compiler or derives an answer from generated code.
The receiver binds each physical input to its preimplementation Git revision.
"""
from copy import deepcopy
import json
from pathlib import Path


ROOT = Path(__file__).resolve().parents[4]
HERE = 'surface/tests/resources/count-iteration/'
FREEZES = {
    'base': '7a9aa1b858579e54110695b1252e3bf868365551',
    'acquirers': 'faaf138b8d96a96c5a5d01c0ec0b14dacba608f1',
    'representations': '23f827771e897849597cd24cd9ed1260a6ec8754',
}
STYLES = ('inline', 'shared')
MODES = {
    'O0': ['-O0'],
    'O2': ['-O2'],
    'sanitized': ['-O1', '-g', '-fsanitize=address,undefined', '-fno-omit-frame-pointer'],
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def same(actual, expected, message):
    require(json.dumps(actual, sort_keys=True) == json.dumps(expected, sort_keys=True), message)


def decode(text):
    def fields(pairs):
        result = {}
        for key, value in pairs:
            require(key not in result, 'duplicate JSON field: ' + key)
            result[key] = value
        return result
    return json.loads(text, object_pairs_hook=fields)


def contexts(read):
    """read takes a packet-relative path; its caller establishes source identity."""
    result = []
    groups = [
        ('legacy', 'legacy/candidate.vive', 'preserved/while.vive', 'legacy/observations.json'),
        ('bound', 'bound/candidate.vive', 'bound/while.vive', 'bound/observations.json'),
        *[(name, f'additional/{name}/candidate.vive', f'additional/{name}/while.vive',
           f'additional/{name}/observations.json')
          for name in ('scalar-overflow', 'owning-zero-exit', 'nested')],
    ]
    for name, candidate, control, cases in groups:
        rows = decode(read(cases))['cases']
        if name == 'bound':
            rows += decode(read('additional/payload-boundary/observations.json'))['cases']
        for treatment, source in (('candidate', candidate), ('while', control)):
            result.append(dict(id=name + '-' + treatment, treatment=treatment,
                source=source, provider='preserved/provider.vive', grant='preserved/provider.vive',
                macro='VIVE_OBSERVER_REPORT', outputs=3, rows=deepcopy(rows)))
    rows = decode(read('migration/contract.json'))['intended_R1']['cases']
    for treatment, source in (('candidate', 'migration/M1.vive'), ('while', 'migration/M1-while.vive')):
        result.append(dict(id='M1-' + treatment, treatment=treatment, source=source,
            provider='migration/provider/owned/library.vive', grant='migration/provider/exit-policy-foreign.vive',
            macro='VIVE_OBSERVER_M1', outputs=1, rows=deepcopy(rows)))
    preheaders = decode(read('acquirers/observations.json'))['cases']
    for name in ('top-level', 'after-loop'):
        rows = [row for row in preheaders if row['source'].startswith(name + '/')]
        for treatment, key in (('candidate', 'source'), ('while', 'control')):
            result.append(dict(id='preheader-' + name + '-' + treatment, treatment=treatment,
                source='acquirers/' + rows[0][key], provider='preserved/provider.vive',
                grant='preserved/provider.vive', macro='VIVE_OBSERVER_PREHEADER', outputs=1,
                rows=deepcopy(rows)))
    require(len(result) == 16 and sum(len(r['rows']) for r in result) == 150,
            'changed frozen R1 context/history counts')
    for context in result:
        for row in context['rows']:
            answer = row['expected_public']
            require(type(answer['ok']) is bool and answer['fault'] is None,
                    'invalid frozen public outcome')
            require(all(type(n) is int and 0 <= n < 2**64 for n in row['inputs'] + answer['words']),
                    'invalid frozen public word')
            require(len(answer['words']) == (context['outputs'] if answer['ok'] else 0),
                    'frozen public word arity changed')
            if 'expected_reference' in row:
                same(row['expected_reference'], dict(inputs=row['inputs'], **answer),
                     'frozen Reference/public literals disagree')
    return result


def units(items):
    return [dict(item, id=item['id'] + '-' + entry + '-' + style,
                 context=item['id'], entry=entry, style=style,
                 rows=[row for row in item['rows'] if row['entry'] == entry])
            for item in items for entry in dict.fromkeys(row['entry'] for row in item['rows'])
            for style in STYLES]


def native_expected(row):
    answer = row['expected_public']
    if 'observer_extension' in row:
        extension = row['observer_extension']
        physical = dict(extension['physical_liveness'])
        same(physical.pop('live_after_entry'), extension['live'], 'inconsistent frozen liveness')
        outputs = extension['public_output_sentinels']
        events = row['expected_native']['events']
        counters = {key: extension[key] for key in
                    ('acquisitions', 'read_attempts', 'close_attempts', 'finalizations', 'live')}
    elif 'expected_output_sentinels' in row:
        outputs = row['expected_output_sentinels']
        events = row['expected_events']
        counters = {key: row['expected_' + key] for key in
                    ('acquisitions', 'read_attempts', 'close_attempts', 'finalizations', 'live')}
        life = row['physical_liveness']
        acquired = counters['acquisitions']
        physical = dict(live_before_open=life['initial'], live_after_open=acquired,
            live_at_each_read=[], live_before_close=1 if acquired else None,
            live_after_close=life['final'] if acquired else None,
            read_and_close_use_exact_opened_file=life['close_uses_exact_opened_file'],
            logical_native_token=life['logical_native_token'])
    else:
        outputs = row['public_output_sentinels']
        events = row['expected_events']
        counters = {key: row[key] for key in ('acquisitions', 'read_attempts', 'close_attempts', 'finalizations')}
        counters['live'] = row['physical_liveness']['after']
        physical = dict(live_before_open=None, live_after_open=None, live_at_each_read=[],
            live_before_close=None, live_after_close=None, read_and_close_use_exact_opened_file=False,
            logical_native_token=row['physical_liveness']['token'])
    same(outputs['unchanged'], outputs['before'] == outputs['after'], 'inconsistent frozen sentinels')
    same(outputs['after'], answer['words'] if answer['ok'] else outputs['before'],
         'frozen output places differ from public result')
    return dict(ok=answer['ok'], words=answer['words'], outputs_before=outputs['before'],
                outputs_after=outputs['after'], events=events, physical=physical, **counters)


def native_arguments(row):
    provider = row.get('provider', dict(bytes=[], open_refused=False, open_code=0,
        read_error_at=0, read_code=0, close_refused=False, close_code=0))
    data = provider['bytes']
    require(len(data) <= 3, 'native observer byte capacity exceeded')
    return [*row['inputs'], *(int(provider[key]) for key in
        ('open_refused', 'open_code', 'read_error_at', 'read_code', 'close_refused', 'close_code')),
        len(data), *(data + [0] * (3 - len(data)))]


def check_abi(interface, item):
    procedures = [p for p in interface['procedures'] if p['name'] == 'surface_export']
    require(len(procedures) == 1, 'missing unique checked callable export')
    proc = procedures[0]
    require(all(not proc[key] for key in ('params', 'keyParams', 'orderParams')), 'generic callable export')
    arity = len(item['rows'][0]['inputs'])
    expected = [dict(ty=dict(kind='word'), entry=True, ok=True, err=True)] * arity
    expected += [dict(ty=dict(kind='word'), entry=False, ok=True, err=False)] * item['outputs']
    same([{key: f[key] for key in ('ty', 'entry', 'ok', 'err')} for f in proc['formals']],
         expected, 'callable ABI differs from independent word contract')
    for i, formal in enumerate(proc['formals']):
        marked = i < arity and item['style'] == 'inline'
        require(formal.get('valueInput') is True if marked else
                formal.get('valueInput') is None or formal.get('valueInput') is False,
                'unexpected callable value-input convention')
        require(all(formal.get(key) is None for key in ('loanFrom', 'loanFromAny', 'pairedFrom')),
                'unexpected callable dependency')
