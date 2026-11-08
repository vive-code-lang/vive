"""Private structural admission of one complete captured observation.

Expected metadata must already be owned by the caller. This does not select or
authenticate a producer, join provider interfaces, check freshness, or solve
ownership. No fixture answers or presentation fallbacks participate.
"""
import json
import re

MAX_WIRE_BYTES = 16384
MAX_BINDINGS = 32
_FIELDS = {'status', 'site', 'live', 'function_return_requires', 'loop', 'bindings',
           'trap_duty', 'name_resolution', 'return_contract', 'domains', 'core_admission', 'boundary'}
_FUNCTION = {'file', 'ordinal', 'name_span', 'name'}
_SITE = {'function', 'ordinal', 'head_span', 'kind'}
_BINDING = {'function', 'ordinal', 'name_span', 'name', 'type', 'mode'}
_BOUNDARY = 'Internal observation only; source/provider/compiler/query freshness and public reply budgets unbound.'


class ObservationError(ValueError):
    def __init__(self, reason):
        self.reason = reason
        super().__init__(reason)


def _need(value, reason='facts'):
    if not value:
        raise ObservationError(reason)


def _keys(value, keys, reason='facts'):
    _need(type(value) is dict and set(value) == keys, reason)


def _text(value):
    _need(type(value) is str and bool(value))


def _ordinal(value):
    _need(type(value) is int and value >= 0)


def _same(left, right, reason):
    pending = [(left, right)]
    while pending:
        actual, expected = pending.pop()
        _need(type(actual) is type(expected), reason)
        if type(expected) is dict:
            _need(set(actual) == set(expected) and all(type(k) is str for k in expected), reason)
            pending.extend((actual[k], v) for k, v in expected.items())
        elif type(expected) is list:
            _need(len(actual) == len(expected), reason)
            pending.extend(zip(actual, expected))
        else:
            _need(expected is None or type(expected) in (str, int, bool), reason)
            _need(actual == expected, reason)


def _json(raw):
    def pairs(rows):
        result = {}
        for key, value in rows:
            _need(key not in result, 'json-profile')
            result[key] = value
        return result

    def refuse(_):
        raise ObservationError('json-profile')

    try:
        value = json.loads(raw.decode('utf-8'), object_pairs_hook=pairs,
                           parse_float=refuse, parse_constant=refuse)
        pending = [value]
        while pending:
            item = pending.pop()
            if type(item) is str:
                item.encode('utf-8')
            elif type(item) is dict:
                pending.extend(item); pending.extend(item.values())
            elif type(item) is list:
                pending.extend(item)
        return value
    except ObservationError:
        raise
    except (UnicodeError, ValueError, RecursionError) as error:
        raise ObservationError('json-profile') from error


def _copy(value):
    """Copy the already parsed finite JSON tree without recursive traversal."""
    result = [None]
    pending = [(value, result, 0)]
    while pending:
        item, parent, key = pending.pop()
        if type(item) is dict:
            copied = dict.fromkeys(item); parent[key] = copied
            pending.extend((part, copied, name) for name, part in item.items())
        elif type(item) is list:
            copied = [None]*len(item); parent[key] = copied
            pending.extend((part, copied, i) for i, part in enumerate(item))
        else:
            parent[key] = item
    return result[0]


def _facts(facts, function, selection, source, body_offsets, max_bindings):
    _keys(facts, _FIELDS)
    _need(facts['status'] == 'collected-internal' and facts['core_admission'] == 'not-run'
          and facts['boundary'] == _BOUNDARY)
    _keys(function, _FUNCTION, 'source-association')
    _ordinal(function['ordinal']); _text(function['file'])
    _keys(selection, {'function', 'function_span', 'statement', 'head_span'}, 'source-association')
    _ordinal(selection['function']); _ordinal(selection['statement'])
    _same(selection['function'], function['ordinal'], 'source-association')
    _same(selection['function_span'], function['name_span'], 'source-association')
    _need(type(source) is str and type(body_offsets) is tuple and len(body_offsets) == 2
          and all(type(n) is int for n in body_offsets), 'source-association')
    start, end = body_offsets
    _need(0 <= start < end <= len(source) and source[start] == '{' and source[end-1] == '}',
          'source-association')
    lines = source.split('\n')
    offsets = [0]
    for line in lines[:-1]:
        offsets.append(offsets[-1]+len(line)+1)

    def span(value):
        _need(type(value) is list and len(value) == 4
              and all(type(n) is int and n >= 1 for n in value)
              and value[0] == value[2] and value[1] < value[3], 'source-association')
        line, first, _, last = value
        _need(line <= len(lines) and last <= len(lines[line-1])+1, 'source-association')
        return offsets[line-1]+first-1, offsets[line-1]+last-1

    def name(record):
        word = record['name']
        _need(type(word) is str and re.fullmatch(r'[A-Za-z_][A-Za-z_0-9]*', word) is not None,
              'source-association')
        first, last = span(record['name_span'])
        _need(source[first:last] == word, 'source-association')
        identifier = 'abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ_0123456789'
        _need((first == 0 or source[first-1] not in identifier)
              and (last == len(source) or source[last] not in identifier), 'source-association')
        return first, last

    _, name_end = name(function)
    _need(name_end <= start, 'source-association')

    def site(record):
        _keys(record, _SITE); _same(record['function'], function, 'source-association')
        _ordinal(record['ordinal']); _text(record['kind'])
        first, last = span(record['head_span'])
        _need(start < first < last < end, 'source-association')
        return first, last

    site(facts['site'])
    _same(facts['site']['ordinal'], selection['statement'], 'source-association')
    _same(facts['site']['head_span'], selection['head_span'], 'source-association')
    _need(type(facts['bindings']) is list)
    _need(len(facts['bindings']) <= max_bindings, 'binding-budget')
    bindings, anchors, order = {}, set(), []
    for binding in facts['bindings']:
        _keys(binding, _BINDING); _same(binding['function'], function, 'source-association')
        _ordinal(binding['ordinal']); _text(binding['type'])
        _need(binding['mode'] is None or type(binding['mode']) is str
              and binding['mode'] in ('view', 'edit', 'take'))
        first, last = name(binding)
        _need(name_end <= first < last < end, 'source-association')
        identity = binding['ordinal']
        _need(identity not in bindings and (first, last) not in anchors)
        bindings[identity] = binding; anchors.add((first, last)); order.append(identity)

    def reference(record):
        _keys(record, _BINDING); _ordinal(record['ordinal'])
        identity = record['ordinal']; _need(identity in bindings)
        _same(record, bindings[identity], 'facts')
        return identity

    first_use = []
    def references(rows):
        _need(type(rows) is list)
        ids = [reference(record) for record in rows]
        _need(len(set(ids)) == len(ids))
        for identity in ids:
            if identity not in first_use:
                first_use.append(identity)
        return ids

    live = references(facts['live'])
    _need(len(live) <= 1)
    required = references(facts['function_return_requires'])
    if facts['loop'] is not None:
        loop = facts['loop']; _keys(loop, {'site', 'kind', 'entry_requires'})
        first, last = site(loop['site'])
        _need(loop['kind'] in ('for', 'while') and loop['kind'] == loop['site']['kind']
              and source[first:last] == loop['kind'])
        references(loop['entry_requires'])
    _need(type(facts['trap_duty']) is list)
    duties = []
    for duty in facts['trap_duty']:
        _keys(duty, {'owner', 'action', 'authority'}); _text(duty['action'])
        owner = reference(duty['owner']); duties.append(owner)
        if owner in required:
            _need(duty['authority'] == 'retained-input' and duty['action'] == 'retain-to-caller')
        else:
            _need(duty['authority'] == 'owning-caller' and duty['action'] != 'retain-to-caller')
    _need(duties == live)
    _need(type(facts['name_resolution']) is dict)
    for word, record in facts['name_resolution'].items():
        identity = reference(record)
        _need(len(live) == 1 and word == bindings[live[0]]['name'] == record['name']
              and identity != live[0])
        if identity not in first_use:
            first_use.append(identity)
    _need(first_use == order)
    contract = facts['return_contract']
    _need(type(contract) is dict or type(contract) is str and bool(contract))
    _need(type(facts['domains']) is dict)
    for word, bounds in facts['domains'].items():
        _text(word)
        _need(type(bounds) is list and len(bounds) == 2
              and all(type(n) is int for n in bounds) and bounds[0] <= bounds[1])


def receive_observation(*, expected_header, expected_dependencies, function, selection,
                        source, body_offsets, returncode, stdout, stderr, max_bindings=32):
    """Admit the full frame; caller passes its selected binding limit, not authority."""
    _need(type(returncode) is int and returncode == 0 and type(stderr) is bytes and stderr == b'',
          'process-result')
    _need(type(stdout) is bytes and len(stdout) <= MAX_WIRE_BYTES, 'wire-budget')
    _need(stdout.endswith(b'\n') and stdout.count(b'\n') == 1, 'wire-framing')
    _need(type(max_bindings) is int and 0 <= max_bindings <= MAX_BINDINGS, 'binding-limit')
    value = _json(stdout)
    _need(type(expected_header) is dict and 'result' not in expected_header, 'header')
    _keys(value, set(expected_header) | {'result'}, 'header')
    _same({k:v for k,v in value.items() if k != 'result'}, expected_header, 'header')
    result = value['result']
    _keys(result, {'status', 'facts', 'dependencies', 'query_admission', 'core_admission', 'public_basis'}, 'result')
    _same({k:v for k,v in result.items() if k not in ('facts', 'dependencies')},
          dict(status='collected-internal-captured-bridge', query_admission='checked-provider-observations',
               core_admission='not-run', public_basis=False), 'result')
    _same(result['dependencies'], expected_dependencies, 'dependencies')
    _facts(result['facts'], function, selection, source, body_offsets, max_bindings)
    return _copy(result['facts'])


def receive_refusal(*, expected_header, allowed_loaded_sets, configured_members,
                    returncode, stdout, stderr):
    """Preserve one selected complete refusal, without facts or freshness.

    Failure paths need their own externally selected complete loaded sets. An
    unselected path is a protocol failure; it never widens the success policy.
    Unwrapped bootstrap rc2 replies cannot enter this rc0 worker-result API.
    """
    _need(type(returncode) is int and returncode == 0 and type(stderr) is bytes and stderr == b'',
          'process-result')
    _need(type(stdout) is bytes and len(stdout) <= MAX_WIRE_BYTES, 'wire-budget')
    _need(stdout.endswith(b'\n') and stdout.count(b'\n') == 1, 'wire-framing')
    container = (list, tuple)
    _need(type(configured_members) in container and len(configured_members) == 43
          and all(type(name) is str and bool(name) for name in configured_members),
          'refusal-loaded-policy')
    configured = list(configured_members)
    _need(configured == sorted(set(configured)), 'refusal-loaded-policy')
    _need(type(allowed_loaded_sets) in container and bool(allowed_loaded_sets),
          'refusal-loaded-policy')
    allowed = []
    for names in allowed_loaded_sets:
        _need(type(names) in container and bool(names)
              and all(type(name) is str and name in configured for name in names),
              'refusal-loaded-policy')
        names = list(names)
        _need(names == sorted(set(names)) and names not in allowed, 'refusal-loaded-policy')
        allowed.append(names)
    value = _json(stdout)
    header_keys = {'status', 'installation', 'runtime', 'configured_members', 'loaded_members'}
    _keys(expected_header, header_keys, 'header')
    _need(expected_header['status'] == 'ok'
          and type(expected_header['configured_members']) is int
          and expected_header['configured_members'] == 43, 'header')
    _keys(value, header_keys | {'result'}, 'header')
    _need(type(value['loaded_members']) is list, 'header')
    selected = next((names for names in allowed if names == value['loaded_members']), None)
    _need(selected is not None, 'header')
    selected_header = {**expected_header, 'loaded_members': list(selected)}
    _same({key: value[key] for key in header_keys}, selected_header, 'header')
    result = value['result']
    _need(type(result) is dict, 'refusal')
    status = result.get('status')
    if status == 'source-rejected':
        _keys(result, {'status', 'diagnostic', 'core_admission'}, 'refusal')
        diagnostic = result['diagnostic']
        required = {'code', 'message', 'line', 'column'}
        _need(type(diagnostic) is dict and required <= set(diagnostic) <= required | {'source'},
              'refusal')
        _need(all(type(diagnostic[key]) is str for key in ('code', 'message'))
              and all(type(diagnostic[key]) is int and diagnostic[key] > 0
                      for key in ('line', 'column'))
              and ('source' not in diagnostic or type(diagnostic['source']) is str), 'refusal')
    else:
        _keys(result, {'status', 'reason', 'core_admission'}, 'refusal')
        _need(status in ('provider-rejected', 'unavailable')
              and type(result['reason']) is str and bool(result['reason']), 'refusal')
        if status == 'provider-rejected':
            _need(result['reason'] == 'provider-rejected', 'refusal')
    _need(result['core_admission'] == 'not-run', 'refusal')
    return _copy(result)
