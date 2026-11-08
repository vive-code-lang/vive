# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Bounded historical inspection data; no execution or edit authority.

Only pure presentation/admission helpers are imported. Store adapters are trusted
byte storage, not producer approval. No current paths, Git or query are consulted.
"""
from dataclasses import dataclass
import hashlib
import json
from pathlib import PurePosixPath
import re

from surface.tools import custody_format, custody_observation

CAPSULE = 'custody-owned-capsule/0'
FOCUS = 'custody-owned-focused/0'
MAX_WIRE = MAX_FOCUS = 16384
MAX_CAPSULE = 32768
MAX_OBJECTS, MAX_BYTES = 128, 1048576
MAX_VALUES, MAX_DEPTH, MAX_INT_BITS = 8192, 32, 4096
GRAPH_LIMITS = dict(modules=32, bytes=262144, depth=16, per_file_bytes=65536)
_OBSERVATION = {'legacyreply', 'request', 'expected_header', 'producer', 'function',
                'body_offsets', 'offset_units', 'source_profile', 'checked_source_profile'}
_FUNCTION = {'file', 'ordinal', 'name_span', 'name'}
_BINDING = {'function', 'ordinal', 'name_span', 'name', 'type', 'mode'}
_SITE = {'function', 'ordinal', 'head_span', 'kind'}


class CapsuleUnavailable(ValueError):
    def __init__(self, phase, reason):
        self.phase, self.reason = phase, reason
        super().__init__(reason)


def _need(value, phase, reason='record'):
    if not value:
        raise CapsuleUnavailable(phase, reason)


def _keys(value, keys, phase, *, extra=False):
    _need(type(value) is dict and (keys <= set(value) if extra else set(value) == keys), phase)


def _text(value, phase):
    _need(type(value) is str and bool(value), phase)


def _path(value, phase):
    _text(value, phase)
    _need('\0' not in value and PurePosixPath(value).is_absolute(), phase)


def _git(value, phase):
    _need(type(value) is str and re.fullmatch('[0-9a-f]{40}', value) is not None, phase)


def _scope(value, phase):
    _need(type(value) is str and re.fullmatch('[A-Za-z0-9._-]{1,64}', value) is not None,
          phase, 'scope')


def _copy(value, phase, limit=MAX_CAPSULE, *, size_phase=None):
    """Bound values before encoding; invalid types differ from bounded overflow."""
    count = scalar_bytes = 0

    def charge(size):
        nonlocal scalar_bytes
        scalar_bytes += size
        _need(scalar_bytes <= limit, size_phase or phase, 'budget')

    def text(item):
        _need(len(item) <= limit, size_phase or phase, 'budget')
        try:
            charge(len(item.encode('utf-8')))
        except UnicodeError as error:
            raise CapsuleUnavailable(phase, 'record') from error
        return item

    def visit(item, depth):
        nonlocal count, scalar_bytes
        count += 1
        _need(count <= MAX_VALUES and depth <= MAX_DEPTH, phase, 'budget')
        if item is None or type(item) is bool:
            size, copied = 5 if item is False else 4, item
        elif type(item) is int:
            _need(item.bit_length() <= MAX_INT_BITS, phase, 'budget')
            size, copied = len(str(item)), item
        elif type(item) is str:
            return text(item)
        elif type(item) is list:
            _need(len(item) <= MAX_VALUES, phase, 'budget')
            return [visit(part, depth+1) for part in item]
        elif type(item) is dict:
            _need(len(item) <= MAX_VALUES, phase, 'budget')
            _need(all(type(key) is str for key in item), phase)
            return {text(key): visit(part, depth+1) for key, part in item.items()}
        else:
            raise CapsuleUnavailable(phase, 'record')
        charge(size)
        return copied

    return visit(value, 0)


def _canonical(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'),
                      ensure_ascii=False, allow_nan=False).encode('utf-8')


def _frame(value, limit, phase):
    raw = _canonical(_copy(value, phase, limit)) + b'\n'
    _need(len(raw) <= limit, phase, 'budget')
    return raw


def _json(raw, limit, phase, *, framed=True, canonical=False):
    _need(type(raw) is bytes, phase)
    _need(len(raw) <= limit, phase, 'budget')
    if framed:
        _need(raw.endswith(b'\n') and raw.count(b'\n') == 1, phase)

    def pairs(rows):
        value = {}
        for key, part in rows:
            _need(key not in value, phase)
            value[key] = part
        return value

    def integer(text):
        _need(len(text.lstrip('-')) <= 1234, phase, 'budget')
        value = int(text)
        _need(value.bit_length() <= MAX_INT_BITS, phase, 'budget')
        return value

    def refuse(_):
        raise CapsuleUnavailable(phase, 'record')

    try:
        value = json.loads(raw.decode('utf-8'), object_pairs_hook=pairs,
                           parse_int=integer, parse_float=refuse, parse_constant=refuse)
    except CapsuleUnavailable:
        raise
    except RecursionError as error:
        raise CapsuleUnavailable(phase, 'budget') from error
    except (UnicodeError, ValueError) as error:
        raise CapsuleUnavailable(phase, 'record') from error
    value = _copy(value, phase, limit)
    if canonical:
        _need(raw == _canonical(value) + (b'\n' if framed else b''), phase)
    return value


def _same(actual, expected, phase, reason='association'):
    # Both operands are already bounded integer JSON; canonical equality retains
    # bool/int distinction, full key sets and array order.
    _need(_canonical(actual) == _canonical(expected), phase, reason)


def _digest(raw):
    return dict(algorithm='sha256', digest=hashlib.sha256(raw).hexdigest(), bytes=len(raw))


def _reference(raw, scope):
    return dict(schema=CAPSULE, scope=scope, **_digest(raw))


def _ref(value, limit, phase, scope=None):
    keys = {'algorithm', 'digest', 'bytes'} | ({'schema', 'scope'} if scope is not None else set())
    _keys(value, keys, phase)
    _need(value['algorithm'] == 'sha256' and type(value['digest']) is str
          and re.fullmatch('[0-9a-f]{64}', value['digest']) is not None
          and type(value['bytes']) is int and 0 < value['bytes'] <= limit, phase)
    if scope is not None:
        _need(value['schema'] == CAPSULE, phase)
        _scope(value['scope'], phase)
        _need(value['scope'] == scope, phase, 'scope')


def _presenter(value, phase):
    _keys(value, {'schema', 'source_identity'}, phase)
    _need(value['schema'] == FOCUS, phase)
    _text(value['source_identity'], phase)


def _span(value, phase):
    _need(type(value) is list and len(value) == 4
          and all(type(n) is int and n >= 1 for n in value)
          and value[0] == value[2] and value[1] < value[3], phase)


def _selection(value, phase):
    _keys(value, {'function', 'function_span', 'statement', 'head_span'}, phase)
    _need(all(type(value[key]) is int and value[key] >= 0 for key in ('function', 'statement')), phase)
    _span(value['function_span'], phase); _span(value['head_span'], phase)


def _function(value, phase):
    _keys(value, _FUNCTION, phase)
    _text(value['file'], phase); _text(value['name'], phase)
    _need(type(value['ordinal']) is int and value['ordinal'] >= 0, phase)
    _span(value['name_span'], phase)


def _fact_shapes(facts, phase):
    """Closed containers only; pure admission below checks references/locations."""
    _keys(facts, custody_format.FIELDS, phase)
    for key in ('status', 'core_admission', 'boundary'):
        _text(facts[key], phase)

    def site(value):
        _keys(value, _SITE, phase); _function(value['function'], phase)
        _need(type(value['ordinal']) is int and value['ordinal'] >= 0, phase)
        _span(value['head_span'], phase); _text(value['kind'], phase)

    def binding(value):
        _keys(value, _BINDING, phase); _function(value['function'], phase)
        _need(type(value['ordinal']) is int and value['ordinal'] >= 0, phase)
        _span(value['name_span'], phase)
        _text(value['name'], phase); _text(value['type'], phase)
        _need(value['mode'] is None or type(value['mode']) is str, phase)

    def bindings(values):
        _need(type(values) is list, phase)
        for value in values:
            binding(value)

    site(facts['site'])
    for key in ('bindings', 'live', 'function_return_requires'):
        bindings(facts[key])
    if facts['loop'] is not None:
        _keys(facts['loop'], {'site', 'kind', 'entry_requires'}, phase)
        site(facts['loop']['site']); _text(facts['loop']['kind'], phase)
        bindings(facts['loop']['entry_requires'])
    _need(type(facts['trap_duty']) is list and type(facts['name_resolution']) is dict, phase)
    for duty in facts['trap_duty']:
        _keys(duty, {'owner', 'action', 'authority'}, phase)
        binding(duty['owner']); _text(duty['action'], phase); _text(duty['authority'], phase)
    for record in facts['name_resolution'].values():
        binding(record)
    _need(type(facts['return_contract']) is dict or
          type(facts['return_contract']) is str and bool(facts['return_contract']), phase)
    _need(type(facts['domains']) is dict, phase)
    for bounds in facts['domains'].values():
        _need(type(bounds) is list and len(bounds) == 2 and all(type(n) is int for n in bounds), phase)


def _objects(value, phase):
    _keys(value, {'source', 'provider', 'interface'}, phase)
    sources, providers = value['source'], value['provider']
    _need(type(sources) is list and bool(sources) and type(providers) is list and bool(providers), phase)
    source_files, provider_files = [], []
    for rows, width, target in ((sources, 4, source_files), (providers, 3, provider_files)):
        seen = set()
        for row in rows:
            _need(type(row) is list and len(row) == width, phase)
            names, text, identity = row[:-2], row[-2], row[-1]
            for name in names:
                _path(name, phase)
            _need(names[0] not in seen, phase, 'association'); seen.add(names[0])
            _need(type(text) is str, phase); _git(identity, phase)
            fields = dict(zip(('logical', 'canonical') if width == 4 else ('canonical',), names))
            target.append(dict(**fields, bytes=len(text.encode('utf-8')), blob=identity))
    _need(sources[0][0] == sources[0][1], phase, 'association')
    interface = value['interface']
    _need(type(interface) is list and len(interface) == 2 and type(interface[0]) is dict, phase)
    _git(interface[1], phase)
    return source_files, provider_files, _canonical(interface[0])


def _legacy(reply, function, source, offsets, phase):
    required = {'entry', 'revision', 'body', 'profile', 'experiment', 'revision_scope',
                'provider_revision', 'core_admission', 'boundaries', 'validation', 'context_status', 'context'}
    _keys(reply, required, phase, extra=True)
    for key in required - {'boundaries', 'context'}:
        _text(reply[key], phase)
    _need(type(reply['boundaries']) is dict, phase)
    _same([reply['validation'], reply['context_status'], reply['core_admission']],
          ['surface-check-passed', 'checked-signatures', 'not-run'], phase)
    _same([reply['entry'], reply['body']], [function['name'], source[slice(*offsets)]], phase)
    context = reply['context']
    _keys(context, {'module', 'entry', 'domains', 'sums', 'resources', 'functions',
                    'callers', 'omitted_functions', 'boundaries'}, phase, extra=True)
    _text(context['module'], phase); _text(context['entry'], phase)
    for key in ('domains', 'sums', 'resources', 'functions', 'boundaries'):
        _need(type(context[key]) is dict, phase)
    _need(type(context['callers']) is list and all(type(name) is str for name in context['callers'])
          and type(context['omitted_functions']) is int and context['omitted_functions'] >= 0, phase)
    _same(context['entry'], function['name'], phase)
    _need(function['name'] in context['functions'], phase, 'association')
    selected = context['functions'][function['name']]
    _keys(selected, {'parameters', 'result', 'public', 'body'}, phase, extra=True)
    _need(type(selected['parameters']) is list and type(selected['public']) is bool, phase)
    _text(selected['result'], phase); _need(type(selected['body']) is str, phase)
    _same([selected['body'], selected['public']], [reply['body'], False], phase)


def _dependencies(observation, objects, phase):
    """Build the full expected value without reading any dependency leaf from W."""
    _keys(observation, _OBSERVATION, phase)
    request, producer, header = (observation[key] for key in ('request', 'producer', 'expected_header'))
    _keys(request, {'schema', 'source', 'provider', 'artifact', 'build_record', 'selection'}, phase)
    _need(request['schema'] == 'internal-captured-bridge-request/1', phase)
    for key in ('source', 'provider', 'artifact', 'build_record'):
        _path(request[key], phase)
    _selection(request['selection'], phase)
    _keys(header, {'status', 'installation', 'runtime', 'configured_members', 'loaded_members'}, phase)
    _need(header['status'] == 'ok' and type(header['runtime']) is dict
          and type(header['configured_members']) is int and header['configured_members'] >= 0
          and type(header['loaded_members']) is list, phase)
    _text(header['installation'], phase)
    loaded = header['loaded_members']
    _need(all(type(name) is str and bool(name) for name in loaded), phase)
    _need(loaded == sorted(set(loaded)), phase, 'association')
    _keys(producer, {'capture', 'query', 'limits', 'trust'}, phase); _text(producer['trust'], phase)
    capture, query, limits = (producer[key] for key in ('capture', 'query', 'limits'))
    _keys(capture, {'installation', 'member_count', 'source_bytes', 'compiler_revision', 'objects'}, phase)
    _git(capture['compiler_revision'], phase); _text(capture['installation'], phase)
    _need(type(capture['objects']) is list and all(type(capture[key]) is int and capture[key] >= 0
          for key in ('member_count', 'source_bytes')), phase)
    names = []
    for row in capture['objects']:
        _need(type(row) is list and len(row) == 2, phase)
        _text(row[0], phase); _git(row[1], phase); names.append(row[0])
    _need(names == sorted(set(names)) and set(loaded) <= set(names), phase, 'association')
    _same([capture['installation'], capture['member_count'], len(names)],
          [header['installation'], header['configured_members'], header['configured_members']], phase)
    _keys(query, {'artifact_blob', 'artifact_bytes', 'build_record_blob', 'historical_build',
                  'historical_Core_tree', 'checked_queries', 'authority'}, phase)
    for key in ('artifact_blob', 'build_record_blob', 'historical_build', 'historical_Core_tree'):
        _git(query[key], phase)
    _need(type(query['artifact_bytes']) is int and query['artifact_bytes'] > 0
          and type(query['checked_queries']) is int, phase)
    _same(query['checked_queries'], 2, phase); _text(query['authority'], phase)
    _keys(limits, {'max_bindings', 'max_walk_entries', 'provider_files', 'provider_bytes',
                   'query_stdout', 'query_stderr', 'query_seconds'}, phase)
    _need(all(type(value) is int and value >= 0 for value in limits.values()), phase)
    _need(limits['max_bindings'] <= 32, phase, 'budget')
    for key in ('source_profile', 'checked_source_profile'):
        _need(type(observation[key]) is str and observation[key] in ('control', 'readonly-bytes'), phase)
    _need(observation['offset_units'] == 'unicode-codepoints', phase)
    function, offsets = observation['function'], observation['body_offsets']
    _function(function, phase)
    _need(type(offsets) is list and len(offsets) == 2 and all(type(n) is int for n in offsets), phase)
    files, provider_files, interface = _objects(objects, phase)
    entry = files[0]['canonical']; source = objects['source'][0][2]
    _need(0 <= offsets[0] < offsets[1] <= len(source), phase, 'association')
    _same(function['file'], PurePosixPath(entry).name, phase)
    _legacy(observation['legacyreply'], function, source, offsets, phase)
    value = dict(kind='internal-captured-scope-origins-dependencies/1', public_revision=False,
        capture=capture, source=dict(requested=request['source'], canonical_entry=entry, files=files),
        provider=dict(requested=request['provider'], canonical_entry=provider_files[0]['canonical'],
                      files=provider_files, interface_blob=objects['interface'][1], interface_bytes=len(interface)),
        query=dict(query, requested_artifact=request['artifact'], requested_build_record=request['build_record']),
        selection=request['selection'], source_profile=observation['source_profile'],
        source_graph_limits=dict(GRAPH_LIMITS), limits=limits, anchor=str(PurePosixPath(entry).parent),
        origins=dict(kind='internal-scope-origins/1', trace_authored_origins=True,
                     parse_source_name=PurePosixPath(entry).name,
                     checked_source_profile=observation['checked_source_profile']), trust=producer['trust'])
    return value, source


def _validate(record, wire, phase):
    _keys(record, {'schema', 'scope', 'objects', 'observation', 'original_wire', 'presenter'}, phase)
    _need(record['schema'] == CAPSULE, phase); _scope(record['scope'], phase)
    _presenter(record['presenter'], phase); _ref(record['original_wire'], MAX_WIRE, phase)
    _need(type(wire) is bytes, phase); _need(len(wire) <= MAX_WIRE, phase, 'budget')
    _same(record['original_wire'], _digest(wire), phase)
    observation = record['observation']
    expected, source = _dependencies(observation, record['objects'], phase)
    reply = _json(wire, MAX_WIRE, phase)
    _keys(reply, set(observation['expected_header']) | {'result'}, phase)
    result = reply['result']
    _keys(result, {'status', 'facts', 'dependencies', 'query_admission', 'core_admission', 'public_basis'}, phase)
    _need(type(result['dependencies']) is dict and type(result['public_basis']) is bool, phase)
    for key in ('status', 'query_admission', 'core_admission'):
        _text(result[key], phase)
    _fact_shapes(result['facts'], phase)
    _need(len(result['facts']['bindings']) <= observation['producer']['limits']['max_bindings'], phase, 'budget')
    try:
        return custody_observation.receive_observation(
            expected_header=observation['expected_header'], expected_dependencies=expected,
            function=observation['function'], selection=observation['request']['selection'], source=source,
            body_offsets=tuple(observation['body_offsets']), returncode=0, stdout=wire, stderr=b'',
            max_bindings=observation['producer']['limits']['max_bindings'])
    except custody_observation.ObservationError as error:
        raise CapsuleUnavailable(phase, 'association') from error


def _focus(record, capsule, facts, phase):
    try:
        encoded = custody_format.encode(facts, style='compact')
        _need(encoded.get('format') == custody_format.COMPACT, phase, 'format')
        _same(custody_format.decode(encoded), facts, phase, 'format')
    except custody_format.FormatUnavailable as error:
        reason = 'budget' if str(error) == 'format-budget' else 'format'
        raise CapsuleUnavailable(phase, reason) from error
    return _frame(dict(schema=FOCUS, status='observation-only', core_admission='not-run', public_basis=False,
        facts=encoded, capsule=_reference(capsule, record['scope'])), MAX_FOCUS, phase)


@dataclass(frozen=True, slots=True)
class Prepared:
    focus: bytes
    capsule: bytes
    wire: bytes

    @property
    def reference(self):
        record = _json(self.capsule, MAX_CAPSULE, 'precondition', canonical=True)
        _keys(record, {'schema', 'scope', 'objects', 'observation', 'original_wire', 'presenter'}, 'precondition')
        _need(record['schema'] == CAPSULE, 'precondition'); _scope(record['scope'], 'precondition')
        return _reference(self.capsule, record['scope'])


@dataclass(frozen=True, slots=True)
class Retained:
    capsule: bytes
    wire: bytes

    @property
    def value(self):
        return _json(self.capsule, MAX_CAPSULE, 'lookup', canonical=True)


def prepare(evidence, *, scope, presenter):
    """Freeze a historical record; structural carriers do not approve execution."""
    _scope(scope, 'precondition')
    try:
        objects, observation_raw, wire = evidence.objects, evidence.observation_json, evidence.worker_stdout
        sources, providers, interface = objects.source, objects.provider, objects.interface
    except AttributeError as error:
        raise CapsuleUnavailable('precondition', 'record') from error
    _need(type(sources) is tuple and type(providers) is tuple and type(interface) is tuple
          and len(interface) == 2, 'precondition')
    _need(type(wire) is bytes, 'precondition')
    _need(len(wire) <= MAX_WIRE, 'precondition', 'budget')
    rows, source_bytes = [], 0
    for values, width in ((sources, 4), (providers, 3)):
        _need(len(values) <= MAX_VALUES, 'precondition', 'budget')
        copied = []
        for row in values:
            _need(type(row) is tuple and len(row) == width and type(row[-2]) is bytes, 'precondition')
            source_bytes += len(row[-2])
            _need(source_bytes <= MAX_CAPSULE, 'format', 'budget')
            try:
                copied.append([*row[:-2], row[-2].decode('utf-8'), row[-1]])
            except UnicodeError as error:
                raise CapsuleUnavailable('precondition', 'record') from error
        rows.append(copied)
    _need(type(observation_raw) is bytes and type(interface[0]) is bytes, 'precondition')
    _need(len(observation_raw) <= MAX_CAPSULE and len(interface[0]) <= MAX_CAPSULE, 'format', 'budget')
    observed = _json(observation_raw, MAX_CAPSULE, 'precondition', framed=False, canonical=True)
    interface_value = _json(interface[0], MAX_CAPSULE, 'precondition', framed=False, canonical=True)
    record = _copy(dict(schema=CAPSULE, scope=scope,
        objects=dict(source=rows[0], provider=rows[1], interface=[interface_value, interface[1]]),
        observation=observed, original_wire=_digest(wire), presenter=presenter),
        'precondition', size_phase='format')
    facts = _validate(record, wire, 'precondition')
    capsule = _frame(record, MAX_CAPSULE, 'format')
    return Prepared(_focus(record, capsule, facts, 'format'), capsule, wire)


def _prepared(prepared, scope):
    _scope(scope, 'precondition')
    _need(type(prepared) is Prepared and type(prepared.focus) is bytes and type(prepared.wire) is bytes,
          'precondition')
    focus, capsule, wire = prepared.focus, prepared.capsule, prepared.wire
    record = _json(capsule, MAX_CAPSULE, 'precondition', canonical=True)
    facts = _validate(record, wire, 'precondition')
    _need(record['scope'] == scope, 'precondition', 'scope')
    _same(_json(focus, MAX_FOCUS, 'precondition', canonical=True),
          _json(_focus(record, capsule, facts, 'format'), MAX_FOCUS, 'precondition'), 'precondition')
    return Prepared(focus, capsule, wire)


def publish(prepared, store, *, scope):
    """Publish two exact companions, with no fallback or claimed rollback."""
    prepared = _prepared(prepared, scope)
    wire_ref = _digest(prepared.wire)
    capsule_ref = _reference(prepared.capsule, scope)
    try:
        objects, size = store.max_objects, store.max_bytes
    except Exception as error:
        raise CapsuleUnavailable('store', 'store-write') from error
    _need(type(objects) is int and type(size) is int, 'store', 'store-write')
    _need(0 <= objects <= MAX_OBJECTS and 0 <= size <= MAX_BYTES, 'store', 'store-write')
    try:
        transaction = store.begin()
        transaction.write_wire(wire_ref['digest'], prepared.wire)
        transaction.write_receipt(capsule_ref['digest'], prepared.capsule)
    except Exception as error:
        raise CapsuleUnavailable('store', 'store-write') from error
    try:
        wire = transaction.read_wire(wire_ref['digest'])
        capsule = transaction.read_receipt(capsule_ref['digest'])
        _need(type(wire) is bytes and wire == prepared.wire and type(capsule) is bytes
              and capsule == prepared.capsule, 'store', 'store-readback')
    except Exception as error:
        raise CapsuleUnavailable('store', 'store-readback') from error
    try:
        store.commit(transaction)
    except Exception as error:
        raise CapsuleUnavailable('store', 'store-commit') from error
    try:
        confirmed, status = store.durability_confirmed, store.durability_status
    except Exception as error:
        raise CapsuleUnavailable('store', 'durability-unconfirmed') from error
    if confirmed is not True or type(status) is not str or status != 'published-fsync-confirmed-on-this-host':
        error = CapsuleUnavailable('store', 'durability-unconfirmed')
        error.durability_status = status
        try:
            error.durability_error = getattr(store, 'durability_error', None)
        except Exception as cause:
            raise error from cause
        if isinstance(error.durability_error, BaseException):
            raise error from error.durability_error
        raise error
    try:
        retained = lookup(capsule_ref, store, scope=scope)
        _need(retained.capsule == prepared.capsule and retained.wire == prepared.wire,
              'store', 'store-readback')
    except Exception as error:
        raise CapsuleUnavailable('store', 'store-readback') from error
    return prepared.focus


def _stored(store, kind, reference):
    try:
        raw = getattr(store, 'read_'+kind)(reference['digest'])
    except KeyError as error:
        raise CapsuleUnavailable('lookup', 'lookup-missing') from error
    except Exception as error:
        raise CapsuleUnavailable('lookup', 'lookup-mismatch') from error
    _need(type(raw) is bytes and len(raw) == reference['bytes']
          and hashlib.sha256(raw).hexdigest() == reference['digest'], 'lookup', 'lookup-mismatch')
    return raw


def lookup(reference, store, *, scope):
    """Check historical stored associations; never reopen paths or re-admit code."""
    _scope(scope, 'lookup')
    reference = _copy(reference, 'lookup')
    _ref(reference, MAX_CAPSULE, 'lookup', scope)
    capsule = _stored(store, 'receipt', reference)
    record = _json(capsule, MAX_CAPSULE, 'lookup', canonical=True)
    _keys(record, {'schema', 'scope', 'objects', 'observation', 'original_wire', 'presenter'}, 'lookup')
    _need(record['schema'] == CAPSULE, 'lookup')
    _need(record['scope'] == scope, 'lookup', 'scope')
    _ref(record['original_wire'], MAX_WIRE, 'lookup')
    wire = _stored(store, 'wire', record['original_wire'])
    facts = _validate(record, wire, 'lookup')
    _focus(record, capsule, facts, 'lookup')
    return Retained(capsule, wire)
