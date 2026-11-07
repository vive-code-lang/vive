# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Saved-data N07 healthy receiver. No launcher, language import or live authority."""
import hashlib
import json
from pathlib import Path

MANIFEST_BLOB = 'f2c32253f3c453a2ab083f523594149e558bba43'
ACTORS = ('healthy-A/mode-0', 'healthy-A/mode-1', 'healthy-B/mode-0', 'healthy-B/mode-1')
MAX_WIRE_BYTES = 16384


class ReaderError(ValueError):
    def __init__(self, reason):
        self.reason = reason
        super().__init__(reason)


def need(value, reason):
    if not value:
        raise ReaderError(reason)


def blob(raw):
    return hashlib.sha1(b'blob ' + str(len(raw)).encode('ascii') + b'\0' + raw).hexdigest()


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'), ensure_ascii=False,
                      allow_nan=False).encode('utf-8')


def strict_json(raw):
    def pairs(rows):
        value = {}
        for key, child in rows:
            need(key not in value, 'json-profile')
            value[key] = child
        return value
    def refuse(unused):
        raise ReaderError('json-profile')
    try:
        return json.loads(raw.decode('utf-8'), object_pairs_hook=pairs,
                          parse_float=refuse, parse_constant=refuse)
    except ReaderError:
        raise
    except (ValueError, UnicodeError, RecursionError) as error:
        raise ReaderError('json-profile') from error


def same(actual, expected, reason):
    pending = [(actual, expected)]
    while pending:
        left, right = pending.pop()
        need(type(left) is type(right), reason)
        if type(right) is dict:
            need(set(left) == set(right) and all(type(key) is str for key in left), reason)
            pending.extend((left[key], value) for key, value in right.items())
        elif type(right) is list:
            need(len(left) == len(right), reason)
            pending.extend(zip(left, right))
        else:
            need(right is None or type(right) in (str, int, bool), reason)
            need(left == right, reason)


class Reader:
    def __init__(self, manual_directory):
        directory = Path(manual_directory)
        raw = (directory / 'MANIFEST.json').read_bytes()
        need(blob(raw) == MANIFEST_BLOB, 'manual-object')
        manifest = strict_json(raw)
        data = {}
        for row in manifest['files']:
            raw = (directory / row['name']).read_bytes()
            need(len(raw) == row['bytes'] and blob(raw) == row['blob'], 'manual-object')
            data[row['name']] = raw  # Decode the same authenticated bytes.
        inputs = strict_json(data['INPUTS.json'])
        replies = strict_json(data['EXPECTED-W.json'])
        same([a['id'] for a in inputs['actors']], list(ACTORS), 'manual-inventory')
        same([a['actor'] for a in replies['actors']], list(ACTORS), 'manual-inventory')
        self._requests = {a['id']: canonical(a['request_json']) for a in inputs['actors']}
        self._replies = {a['actor']: canonical(a['W']) for a in replies['actors']}

    def _actor(self, actor):
        need(type(actor) is str and actor in ACTORS, 'actor-selection')
        return actor

    def expected_request(self, actor):
        return strict_json(self._requests[self._actor(actor)])

    def expected_reply(self, actor):
        return strict_json(self._replies[self._actor(actor)])

    def receive(self, actor, *, sent_request, returncode, stdout, stderr):
        """Return a fresh full-fact copy only after the complete W passed."""
        need(type(stdout) is bytes, 'wire-type')
        need(len(stdout) <= MAX_WIRE_BYTES, 'wire-budget')
        need(type(returncode) is int and returncode == 0 and type(stderr) is bytes
             and stderr == b'', 'process-result')
        need(stdout.endswith(b'\n') and stdout.count(b'\n') == 1, 'wire-framing')
        actual = strict_json(stdout)
        expected = self.expected_reply(actor)
        same(sent_request, self.expected_request(actor), 'request-association')
        need(type(actual) is dict and set(actual) == set(expected), 'outer-shape')
        for key in ('status', 'installation', 'configured_members'):
            same(actual[key], expected[key], 'capture-identity')
        same(actual['runtime'], expected['runtime'], 'runtime')
        same(actual['loaded_members'], expected['loaded_members'], 'loaded-members')
        result, wanted = actual['result'], expected['result']
        need(type(result) is dict and set(result) == set(wanted), 'result-shape')
        for key in ('status', 'query_admission', 'core_admission', 'public_basis'):
            same(result[key], wanted[key], 'result-authority')
        same(result['dependencies'], wanted['dependencies'], 'dependencies')
        same(result['facts'], wanted['facts'], 'facts')
        return strict_json(canonical(result['facts']))
