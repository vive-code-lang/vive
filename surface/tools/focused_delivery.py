"""Pure focused-delivery protocol; no checker, filesystem store or provenance.

Synthetic manual identities can exercise serialization. They are never approved
compiler/presenter identities. A real sealed-worker receiver and FileStore remain
unimplemented. Functions raise DeliveryUnavailable; failure() renders its frame.
"""
from dataclasses import dataclass
import hashlib
import json
import re

from surface.tools import custody_format

MAX_WIRE = MAX_FOCUS = 16384
MAX_RECEIPT = 32768
MAX_VALUES, MAX_DEPTH, MAX_INT_BITS = 8192, 32, 4096
PHASES = frozenset(('precondition', 'format', 'store', 'lookup'))
REASONS = frozenset(('reference-schema', 'wire-frame', 'wire-budget',
    'reply-mismatch', 'format-budget', 'receipt-budget', 'focus-budget',
    'store-write', 'store-readback', 'lookup-missing', 'lookup-mismatch',
    'lookup-noncanonical', 'wire-companion-missing', 'wire-companion-mismatch'))


class DeliveryUnavailable(ValueError):
    def __init__(self, phase, reason):
        self.phase, self.reason = phase, reason
        super().__init__(reason)


def _need(value, phase, reason):
    if not value:
        raise DeliveryUnavailable(phase, reason)


def _copy(value, limit, phase, reason):
    """Bound JSON work before canonicalization; no semantic fact inference."""
    count = scalar_bytes = 0
    def charge(size):
        nonlocal scalar_bytes
        scalar_bytes += size
        _need(scalar_bytes <= limit, phase, reason)
    def text(value):
        _need(len(value) <= limit, phase, reason)
        try:
            charge(len(value.encode('utf-8')))
        except UnicodeError as error:
            raise DeliveryUnavailable(phase, reason) from error
        return value
    def visit(item, depth):
        nonlocal count
        count += 1
        _need(count <= MAX_VALUES and depth <= MAX_DEPTH, phase, reason)
        if item is None or type(item) is bool:
            charge(5 if item is False else 4)
            return item
        if type(item) is int:
            _need(item.bit_length() <= MAX_INT_BITS, phase, reason)
            charge(len(str(item)))
            return item
        if type(item) is str:
            return text(item)
        if type(item) is list:
            _need(len(item) <= MAX_VALUES, phase, reason)
            return [visit(part, depth + 1) for part in item]
        if type(item) is dict:
            _need(len(item) <= MAX_VALUES and all(type(key) is str for key in item), phase, reason)
            return {text(key): visit(part, depth + 1) for key, part in item.items()}
        raise DeliveryUnavailable(phase, reason)
    return visit(value, 0)


def _canonical(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'),
                      ensure_ascii=False, allow_nan=False).encode('utf-8')


def frame(value, limit, phase, reason):
    """Canonical LF-inclusive component framing; asserts no observation truth."""
    _need(type(limit) is int and 0 < limit <= MAX_RECEIPT and
          type(phase) is str and phase in PHASES and
          type(reason) is str and reason in REASONS,
          'precondition', 'reference-schema')
    copied = _copy(value, limit, phase, reason)
    raw = _canonical(copied) + b'\n'
    _need(len(raw) <= limit, phase, reason)
    return raw


def _parse(raw, limit, phase, reason, budget_reason=None):
    _need(type(raw) is bytes, phase, reason)
    _need(len(raw) <= limit, phase, budget_reason or reason)
    _need(raw.endswith(b'\n') and raw.count(b'\n') == 1 and not raw.startswith(b'\xef\xbb\xbf'), phase, reason)
    def pairs(rows):
        result = {}
        for key, value in rows:
            _need(key not in result, phase, reason)
            result[key] = value
        return result
    def integer(text):
        # 4096-bit magnitudes need at most1234 decimal digits. Bound before int().
        _need(len(text.lstrip('-')) <= 1234, phase, reason)
        value = int(text)
        _need(value.bit_length() <= MAX_INT_BITS, phase, reason)
        return value
    def refuse(_):
        raise DeliveryUnavailable(phase, reason)
    try:
        parsed = json.loads(raw.decode('utf-8'), object_pairs_hook=pairs,
            parse_int=integer, parse_float=refuse, parse_constant=refuse)
        return _copy(parsed, limit, phase, reason)
    except DeliveryUnavailable:
        raise
    except (UnicodeError, ValueError, RecursionError, OverflowError) as error:
        raise DeliveryUnavailable(phase, reason) from error


def _reference(raw):
    return dict(algorithm='sha256', digest=hashlib.sha256(raw).hexdigest(), bytes=len(raw))


def _ref(value, limit, phase='lookup'):
    _need(type(value) is dict and len(value) == 3 and
          set(value) == {'algorithm', 'digest', 'bytes'}, phase, 'reference-schema')
    _need(type(value['algorithm']) is str and value['algorithm'] == 'sha256' and
          type(value['digest']) is str and len(value['digest']) == 64 and
          re.fullmatch('[0-9a-f]{64}', value['digest']) is not None and
          type(value['bytes']) is int and 0 < value['bytes'] <= limit,
          phase, 'reference-schema')
    return dict(value)


def _presenter(value, phase='precondition', reason='reply-mismatch'):
    _need(type(value) is dict and set(value) == {'schema', 'source_identity'} and
          value['schema'] == 'custody-focused/0' and
          type(value['source_identity']) is str and bool(value['source_identity']), phase, reason)


def _success(reply, phase='precondition', reason='reply-mismatch'):
    """Success-envelope shape only: no source/profile/provider authentication."""
    outer = {'status', 'installation', 'runtime', 'configured_members', 'loaded_members', 'result'}
    inner = {'status', 'facts', 'dependencies', 'query_admission', 'core_admission', 'public_basis'}
    _need(type(reply) is dict and outer <= set(reply), phase, reason)
    _need(reply['status'] == 'ok' and type(reply['installation']) is str and
          bool(reply['installation']) and type(reply['runtime']) is dict and
          type(reply['configured_members']) is int and reply['configured_members'] >= 0 and
          type(reply['loaded_members']) is list and
          all(type(name) is str for name in reply['loaded_members']), phase, reason)
    result = reply['result']
    _need(type(result) is dict and inner <= set(result) and
          result['status'] == 'collected-internal-captured-bridge' and
          result['query_admission'] == 'checked-provider-observations' and
          result['core_admission'] == 'not-run' and result['public_basis'] is False and
          type(result['dependencies']) is dict and type(result['facts']) is dict,
          phase, reason)
    _need(result['facts'].get('status') == 'collected-internal' and
          result['facts'].get('core_admission') == 'not-run', phase, reason)


@dataclass(frozen=True, slots=True)
class Prepared:
    focus: bytes
    receipt: bytes
    wire: bytes

    @property
    def reference(self):
        """Fresh JSON reference; mutating it cannot mutate this prepared value."""
        _need(type(self.receipt) is bytes and 0 < len(self.receipt) <= MAX_RECEIPT,
              'precondition', 'reference-schema')
        return _reference(self.receipt)


def expanded(original_wire):
    """Validate the original worker frame, then return those exact bytes."""
    parsed = _parse(original_wire, MAX_WIRE, 'precondition', 'wire-frame', 'wire-budget')
    _need(type(parsed) is dict, 'precondition', 'wire-frame')
    return original_wire


def prepare(request, reply, original_wire, presenter):
    """Build all immutable bytes without storage or provenance assertions."""
    wire_reply = _parse(original_wire, MAX_WIRE, 'precondition', 'wire-frame', 'wire-budget')
    # Request can be larger than the worker reply; the complete receipt bounds it.
    request = _copy(request, MAX_RECEIPT, 'format', 'receipt-budget')
    reply = _copy(reply, MAX_WIRE, 'precondition', 'reply-mismatch')
    presenter = _copy(presenter, MAX_RECEIPT, 'format', 'receipt-budget')
    _need(type(request) is dict and _canonical(reply) == _canonical(wire_reply), 'precondition', 'reply-mismatch')
    _success(reply); _presenter(presenter)
    try:
        facts = custody_format.encode(reply['result']['facts'], style='compact')
        decoded = custody_format.decode(facts)
        _need(_canonical(decoded) == _canonical(reply['result']['facts']), 'format', 'reply-mismatch')
    except custody_format.FormatUnavailable as error:
        raise DeliveryUnavailable('format', 'format-budget') from error
    receipt = frame(dict(schema='custody-receipt/0', request=request, reply=reply,
        presenter=presenter, original_wire=_reference(original_wire)), MAX_RECEIPT, 'format', 'receipt-budget')
    focus = frame(dict(schema='custody-focused/0', status='observation-only',
        core_admission='not-run', public_basis=False, facts=facts, receipt=_reference(receipt)),
        MAX_FOCUS, 'format', 'focus-budget')
    return Prepared(focus=focus, receipt=receipt, wire=original_wire)


def _check_prepared(prepared):
    _need(type(prepared) is Prepared and type(prepared.focus) is bytes and
          type(prepared.receipt) is bytes and type(prepared.wire) is bytes,
          'precondition', 'reply-mismatch')
    try:
        body = _parse(prepared.receipt, MAX_RECEIPT, 'precondition', 'reply-mismatch')
        _need(type(body) is dict and set(body) == {'schema', 'request', 'reply', 'presenter', 'original_wire'} and
              body['schema'] == 'custody-receipt/0', 'precondition', 'reply-mismatch')
        rebuilt = prepare(body['request'], body['reply'], prepared.wire, body['presenter'])
        _need(prepared == rebuilt, 'precondition', 'reply-mismatch')
    except DeliveryUnavailable as error:
        raise DeliveryUnavailable('precondition', 'reply-mismatch') from error
    return rebuilt


def publish(prepared, store):
    """Return focus only after both staged readbacks and atomic commit."""
    # Own a new checked snapshot before invoking any trusted storage adapter.
    prepared = _check_prepared(prepared)
    wire_ref, receipt_ref = _reference(prepared.wire), prepared.reference
    try:
        transaction = store.begin()
        transaction.write_wire(wire_ref['digest'], prepared.wire)
        transaction.write_receipt(receipt_ref['digest'], prepared.receipt)
    except Exception as error:
        raise DeliveryUnavailable('store', 'store-write') from error
    try:
        wire = transaction.read_wire(wire_ref['digest'])
        receipt = transaction.read_receipt(receipt_ref['digest'])
        _need(type(wire) is bytes and wire == prepared.wire and
              type(receipt) is bytes and receipt == prepared.receipt, 'store', 'store-readback')
    except Exception as error:
        raise DeliveryUnavailable('store', 'store-readback') from error
    try:
        store.commit(transaction)
    except Exception as error:
        raise DeliveryUnavailable('store', 'store-write') from error
    return prepared.focus


def _object(reference, store, kind, limit, missing, mismatch):
    reference = _ref(reference, limit)
    try:
        raw = getattr(store, 'read_'+kind)(reference['digest'])
    except KeyError as error:
        raise DeliveryUnavailable('lookup', missing) from error
    except Exception as error:
        raise DeliveryUnavailable('lookup', mismatch) from error
    _need(type(raw) is bytes and len(raw) == reference['bytes'] and
          hashlib.sha256(raw).hexdigest() == reference['digest'], 'lookup', mismatch)
    return raw


def original(reference, store):
    """Fetch an original-wire reference, never a receipt-reference fallback."""
    raw = _object(reference, store, 'wire', MAX_WIRE, 'wire-companion-missing', 'wire-companion-mismatch')
    parsed = _parse(raw, MAX_WIRE, 'lookup', 'wire-companion-mismatch')
    _need(type(parsed) is dict, 'lookup', 'wire-companion-mismatch')
    return raw


def lookup(reference, store):
    """Return exact canonical R after validating R and its exact W companion."""
    raw = _object(reference, store, 'receipt', MAX_RECEIPT, 'lookup-missing', 'lookup-mismatch')
    body = _parse(raw, MAX_RECEIPT, 'lookup', 'lookup-mismatch')
    _need(frame(body, MAX_RECEIPT, 'lookup', 'lookup-mismatch') == raw, 'lookup', 'lookup-noncanonical')
    _need(type(body) is dict and set(body) == {'schema', 'request', 'reply', 'presenter', 'original_wire'} and
          body['schema'] == 'custody-receipt/0' and type(body['request']) is dict, 'lookup', 'lookup-mismatch')
    _presenter(body['presenter'], 'lookup', 'lookup-mismatch')
    _success(body['reply'], 'lookup', 'lookup-mismatch')
    wire = original(body['original_wire'], store)
    _need(_canonical(_parse(wire, MAX_WIRE, 'lookup', 'wire-companion-mismatch')) ==
          _canonical(body['reply']), 'lookup', 'wire-companion-mismatch')
    return raw


def failure(phase, reason):
    """Render a protocol refusal; original Source/provider failures stay separate."""
    _need(type(phase) is str and phase in PHASES and type(reason) is str and reason in REASONS,
          'precondition', 'reference-schema')
    return frame(dict(schema='custody-delivery-failure/0', status='unavailable', phase=phase,
        reason=reason, core_admission='not-run', public_basis=False), MAX_FOCUS, 'format', 'format-budget')


class _Transaction:
    def __init__(self, owner):
        self._owner = owner
        self._wire, self._receipt = {}, {}
        self._wire_read = self._receipt_read = False
        self._done = False

    def _write(self, kind, digest, raw, limit):
        _need(not self._done and type(raw) is bytes and 0 < len(raw) <= limit and
              type(digest) is str and len(digest) == 64 and re.fullmatch('[0-9a-f]{64}', digest) is not None and
              hashlib.sha256(raw).hexdigest() == digest, 'store', 'store-write')
        rows = getattr(self, '_'+kind)
        _need(not rows or digest in rows and rows[digest] == raw, 'store', 'store-write')
        rows[digest] = raw
        setattr(self, '_'+kind+'_read', False)

    def write_wire(self, digest, raw):
        self._write('wire', digest, raw, MAX_WIRE)

    def write_receipt(self, digest, raw):
        self._write('receipt', digest, raw, MAX_RECEIPT)

    def read_wire(self, digest):
        _need(not self._done, 'store', 'store-readback')
        raw = self._wire[digest]; self._wire_read = True
        return raw

    def read_receipt(self, digest):
        _need(not self._done, 'store', 'store-readback')
        raw = self._receipt[digest]; self._receipt_read = True
        return raw


class MemoryStore:
    """Bound committed objects; each unpublished transaction stages <=2 objects.

    No disk, eviction, overwrite or concurrency guarantee. Retaining arbitrary
    many begin() results is caller-owned memory, not a whole-process memory cap.
    Custom adapters must preserve atomic commit; faults can wrap staged methods.
    """
    def __init__(self, *, max_objects=128, max_bytes=1048576):
        _need(type(max_objects) is int and 0 <= max_objects <= 4096 and
              type(max_bytes) is int and 0 <= max_bytes <= 64*1024*1024, 'store', 'store-write')
        self._limits = (max_objects, max_bytes)
        self._wires, self._receipts = {}, {}

    @property
    def max_objects(self):
        return self._limits[0]

    @property
    def max_bytes(self):
        return self._limits[1]

    def begin(self):
        return _Transaction(self)

    def commit(self, transaction):
        _need(type(transaction) is _Transaction and transaction._owner is self and
              not transaction._done and transaction._wire_read and transaction._receipt_read and
              len(transaction._wire) == len(transaction._receipt) == 1, 'store', 'store-write')
        wires, receipts = dict(self._wires), dict(self._receipts)
        for existing, staged, limit in [(wires, transaction._wire, MAX_WIRE),
                                         (receipts, transaction._receipt, MAX_RECEIPT)]:
            for digest, raw in staged.items():
                _need(type(raw) is bytes and 0 < len(raw) <= limit and
                      hashlib.sha256(raw).hexdigest() == digest and
                      (digest not in existing or existing[digest] == raw), 'store', 'store-write')
                existing[digest] = raw
        _need(len(wires)+len(receipts) <= self.max_objects and
              sum(map(len, wires.values()))+sum(map(len, receipts.values())) <= self.max_bytes,
              'store', 'store-write')
        # All checks/copy allocations precede visibility; single-threaded store.
        self._wires, self._receipts = wires, receipts
        transaction._done = True

    def read_wire(self, digest):
        return self._wires[digest]

    def read_receipt(self, digest):
        return self._receipts[digest]
