"""Internal lossless facts presentation; no checking, basis or public CLI."""
from copy import deepcopy
import json

COMPACT = 'custody-facts-local/0'
EXPANDED = 'custody-facts-expanded/0'
MAX_BYTES, MAX_VALUES, MAX_DEPTH, MAX_BINDINGS = 16384, 8192, 32, 32
FIELDS = {'status', 'site', 'live', 'function_return_requires', 'loop', 'bindings',
          'trap_duty', 'name_resolution', 'return_contract', 'domains', 'core_admission', 'boundary'}
FUNCTION = {'file', 'ordinal', 'name_span', 'name'}
BINDING = {'function', 'ordinal', 'name_span', 'name', 'type', 'mode'}
SITE = {'function', 'ordinal', 'head_span', 'kind'}


class FormatUnavailable(ValueError):
    pass


def _need(value, reason='invalid-compact-facts'):
    if not value:
        raise FormatUnavailable(reason)


def _wire(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'), ensure_ascii=False,
                      allow_nan=False).encode('utf-8')


def _bounded_copy(value):
    count = scalar_bytes = 0
    def charge(size):
        nonlocal scalar_bytes
        scalar_bytes += size
        _need(scalar_bytes <= MAX_BYTES, 'format-budget')
    def text(item):
        _need(len(item) <= MAX_BYTES, 'format-budget')
        try:
            charge(len(item.encode('utf-8')))
        except UnicodeError as error:
            raise FormatUnavailable('integer-JSON-profile') from error
        return item
    def visit(item, depth):
        nonlocal count
        count += 1
        _need(count <= MAX_VALUES and depth <= MAX_DEPTH, 'format-budget')
        if item is None or type(item) is bool:
            charge(5 if item is False else 4)
            return item
        if type(item) is int:
            _need(item.bit_length() <= 4096, 'format-budget')
            charge(len(str(item)))
            return item
        if type(item) is str:
            return text(item)
        if type(item) is list:
            _need(len(item) <= MAX_VALUES, 'format-budget')
            return [visit(part, depth + 1) for part in item]
        if type(item) is dict:
            _need(len(item) <= MAX_VALUES, 'format-budget')
            _need(all(type(key) is str and len(key) <= MAX_BYTES for key in item), 'integer-JSON-profile')
            return {text(key): visit(part, depth + 1) for key, part in item.items()}
        raise FormatUnavailable('integer-JSON-profile')
    copied = visit(value, 0)
    try:
        _need(len(_wire(copied)) <= MAX_BYTES, 'format-budget')
    except (UnicodeError, ValueError, RecursionError) as error:
        if isinstance(error, FormatUnavailable):
            raise
        raise FormatUnavailable('integer-JSON-profile') from error
    return copied


def _keys(value, keys):
    _need(type(value) is dict and set(value) == keys)


def _ordinal(value):
    _need(type(value) is int and value >= 0)
    return value


def _span(value):
    _need(type(value) is list and len(value) == 4 and
          all(type(n) is int and n >= 1 for n in value) and
          value[0] == value[2] and value[1] < value[3])
    return list(value)


def _text(value):
    _need(type(value) is str and bool(value))
    return value


def decode(value):
    """Expand a bounded representation; this authenticates no semantic fact."""
    encoded = _bounded_copy(value)
    _need(type(encoded) is dict)
    if encoded.get('format') == EXPANDED:
        _keys(encoded, {'format', 'v'})
        _need(type(encoded['v']) is dict)
        return _bounded_copy(encoded['v'])
    _keys(encoded, {'format', 'f', 'b', 'v'})
    _need(encoded['format'] == COMPACT)
    f, rows, v = encoded['f'], encoded['b'], encoded['v']
    _need(type(f) is list and len(f) == 4)
    function = dict(file=_text(f[0]), ordinal=_ordinal(f[1]), name_span=_span(f[2]), name=_text(f[3]))
    _need(type(rows) is list and len(rows) <= MAX_BINDINGS)
    bindings = []; ordinals = set()
    for row in rows:
        _need(type(row) is list and len(row) == 5)
        ordinal = _ordinal(row[0]); _need(ordinal not in ordinals); ordinals.add(ordinal)
        _need(row[4] is None or type(row[4]) is str)
        bindings.append(dict(function=deepcopy(function), ordinal=ordinal, name_span=_span(row[1]),
                             name=_text(row[2]), type=deepcopy(row[3]), mode=row[4]))
    def reference(index):
        _need(type(index) is int and 0 <= index < len(bindings))
        return deepcopy(bindings[index])
    def references(values):
        _need(type(values) is list)
        return [reference(index) for index in values]
    def site(row):
        _need(type(row) is list and len(row) == 3)
        return dict(function=deepcopy(function), ordinal=_ordinal(row[0]), head_span=_span(row[1]), kind=_text(row[2]))
    _keys(v, FIELDS - {'bindings'})
    result = deepcopy(v)
    result.update(site=site(v['site']), bindings=deepcopy(bindings), live=references(v['live']),
                  function_return_requires=references(v['function_return_requires']))
    if v['loop'] is not None:
        loop = v['loop']; _keys(loop, {'site', 'kind', 'entry_requires'})
        result['loop'] = dict(site=site(loop['site']), kind=_text(loop['kind']),
                              entry_requires=references(loop['entry_requires']))
    _need(type(v['trap_duty']) is list and type(v['name_resolution']) is dict)
    result['trap_duty'] = []
    for row in v['trap_duty']:
        _need(type(row) is list and len(row) == 3)
        result['trap_duty'].append(dict(owner=reference(row[0]), action=_text(row[1]), authority=_text(row[2])))
    result['name_resolution'] = {name: reference(index) for name, index in v['name_resolution'].items()}
    return _bounded_copy(result)


def _compact(facts):
    _keys(facts, FIELDS)
    _keys(facts['site'], SITE)
    function = facts['site']['function']; _keys(function, FUNCTION)
    _need(type(facts['bindings']) is list and len(facts['bindings']) <= MAX_BINDINGS)
    f = [function[key] for key in ('file', 'ordinal', 'name_span', 'name')]
    rows, positions = [], {}
    for binding in facts['bindings']:
        _keys(binding, BINDING)
        _need(_wire(binding['function']) == _wire(function))
        key = _wire(binding); _need(key not in positions)
        positions[key] = len(rows)
        rows.append([binding[key] for key in ('ordinal', 'name_span', 'name', 'type', 'mode')])
    def reference(binding):
        key = _wire(binding); _need(key in positions)
        return positions[key]
    def site(value):
        _keys(value, SITE); _need(_wire(value['function']) == _wire(function))
        return [value[key] for key in ('ordinal', 'head_span', 'kind')]
    v = {key: part for key, part in facts.items() if key != 'bindings'}
    v.update(site=site(facts['site']), live=[reference(b) for b in facts['live']],
             function_return_requires=[reference(b) for b in facts['function_return_requires']])
    if facts['loop'] is not None:
        loop = facts['loop']; _keys(loop, {'site', 'kind', 'entry_requires'})
        v['loop'] = dict(site=site(loop['site']), kind=loop['kind'], entry_requires=[reference(b) for b in loop['entry_requires']])
    v['trap_duty'] = []
    for duty in facts['trap_duty']:
        _keys(duty, {'owner', 'action', 'authority'})
        v['trap_duty'].append([reference(duty['owner']), duty['action'], duty['authority']])
    _need(type(facts['name_resolution']) is dict)
    v['name_resolution'] = {name: reference(b) for name, b in facts['name_resolution'].items()}
    encoded = dict(format=COMPACT, f=f, b=rows, v=v)
    _need(_wire(decode(encoded)) == _wire(facts))
    return encoded


def encode(facts, *, style='compact'):
    """Factor exactly known records; preserve other valid JSON through fallback."""
    _need(style in ('compact', 'expanded', 'auto'), 'format-style')
    full = _bounded_copy(facts); _need(type(full) is dict, 'facts-object-required')
    expanded = dict(format=EXPANDED, v=full)
    candidate = expanded
    if style != 'expanded':
        try:
            candidate = _compact(full)
        except (FormatUnavailable, KeyError, TypeError):
            candidate = expanded
    if style == 'auto' and len(_wire(expanded)) < len(_wire(candidate)):
        candidate = expanded
    return _bounded_copy(candidate)
