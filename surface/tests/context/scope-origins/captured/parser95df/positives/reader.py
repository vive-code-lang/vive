# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Closed eight-actor saved-data reader, never arbitrary-program authority.

The qualified pure consumer supplies complete frame/structural admission. These
independent fixtures additionally require exact complete manual W values. No
producer, runtime, live path freshness or execution grant is established here.
"""
from copy import deepcopy
import hashlib
import json
import os
from pathlib import Path
import stat

from surface.tools import custody_observation as observation

DATA_REVISION = '6c07d8ae2befb3b9751acb82978f27c30764f22d'
DIRECTORY = 'surface/tests/context/scope-origins/captured/parser95df/positives'
MANIFEST_BYTES, MANIFEST_BLOB = 1133, 'dd831c35f40f615dda45b4826a40c45ad7c44016'
OBJECTS = (
    ('ACTORS.json', 37420, 'c26323013b6b44df06f63c2d6eca2d45a589cc20'),
    ('DEPENDENCY-BASE.json', 7363, '77bb48f43faa83678c3430856a0fa3ac94b5cc5c'),
    ('HEADERS.json', 6059, '55d30238357fba237c42b13e693efe98936b8f07'),
    ('INPUTS.json', 6186, '2f2ad1ddcf7b5c31a82a174ca976ff4886aea575'),
    ('ORIGINAL-POSITIVES.json', 15870, 'c00bef909345f799a6c2ec73f1ebfd8c8928f767'),
    ('PROVIDER-INTERFACE.json', 3099, '58cd334ea3f396f7c7cdb41bc7c680a9536f9071'),
    ('SOURCE-SELECTION.json', 1510, 'c607bc0e9373d231ac8e94b997bf526e85eb88a9'),
)
ACTORS = ('P01/m0', 'P02/m0', 'P03/m0', 'P04/m0', 'P01/m1', 'P02/m1', 'P03/m1', 'P04/m1')


class ReaderError(ValueError):
    def __init__(self, reason):
        self.reason = reason
        super().__init__(reason)


def _need(value, reason):
    if not value:
        raise ReaderError(reason)


def _blob(raw):
    return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()


def _wire(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'), ensure_ascii=False,
                      allow_nan=False).encode('utf-8')+b'\n'


def _same(actual, expected, reason):
    try:
        observation._same(actual, expected, reason)
    except observation.ObservationError as error:
        raise ReaderError(error.reason) from error


def _identity(info):
    return (info.st_dev, info.st_ino, info.st_mode, info.st_nlink, info.st_size,
            info.st_mtime_ns, info.st_ctime_ns)


def _read_object(path, size, digest):
    """Bound one readonly regular-file read; not an atomic multi-file snapshot."""
    try:
        before = path.lstat()
        _need(stat.S_ISREG(before.st_mode) and before.st_size == size, 'manual-object')
        flags = os.O_RDONLY | getattr(os, 'O_CLOEXEC', 0) | getattr(os, 'O_NOFOLLOW', 0) | getattr(os, 'O_NONBLOCK', 0)
        fd = os.open(path, flags)
        try:
            _need(_identity(os.fstat(fd)) == _identity(before), 'manual-object')
            raw = os.read(fd, size+1)
            _need(_identity(os.fstat(fd)) == _identity(before)
                  and _identity(path.lstat()) == _identity(before), 'manual-object')
        finally:
            os.close(fd)
        _need(len(raw) == size and _blob(raw) == digest, 'manual-object')
        return observation._json(raw)
    except ReaderError:
        raise
    except (OSError, ValueError, observation.ObservationError) as error:
        raise ReaderError('manual-object') from error


def _body_offsets(source, function):
    # These two pinned sources have simple brace bodies, no strings or comments
    # containing braces. This is fixture extraction, not a general Source parser.
    line, column, _, end_column = function['name_span']
    start = sum(len(part)+1 for part in source.split('\n')[:line-1])+column-1
    _need(source[start:start+end_column-column] == function['name'], 'manual-source')
    opening = source.index('{', start)
    depth = 0
    for end in range(opening, len(source)):
        depth += (source[end] == '{')-(source[end] == '}')
        if depth == 0:
            return opening, end+1
    raise ReaderError('manual-source')


def _framing(value, expected):
    # These hashes constrain independent expected assembly only. Received JSON
    # may have equivalent single-line whitespace within the full wire cap.
    raw = _wire(value)
    _same([len(raw), _blob(raw), hashlib.sha256(raw).hexdigest()],
          [expected['bytes'], expected['blob'], expected['sha256']], 'manual-framing')
    return raw


class Reader:
    def __init__(self, root):
        try:
            directory = Path(root).resolve(strict=True)/DIRECTORY
            _need(directory.resolve(strict=True) == directory, 'manual-object')
        except OSError as error:
            raise ReaderError('manual-object') from error
        manifest = _read_object(directory/'MANIFEST.json', MANIFEST_BYTES, MANIFEST_BLOB)
        _same(manifest['files'], [dict(path=name, bytes=size, blob=digest)
                                  for name,size,digest in OBJECTS], 'manual-inventory')
        data = {name:_read_object(directory/name,size,digest) for name,size,digest in OBJECTS}
        actors = data['ACTORS.json']['actors']
        _same([row['id'] for row in actors], list(ACTORS), 'manual-inventory')
        sources = {row['id']:row for row in data['ORIGINAL-POSITIVES.json']['sources']}
        records = {row['id']:row for row in data['ORIGINAL-POSITIVES.json']['records']}
        base = data['DEPENDENCY-BASE.json']
        self._requests, self._replies, self._contexts = {}, {}, {}
        for row in actors:
            name = row['id']; selected = row['request']['selection']
            source = sources[row['source_id']]
            function = dict(file=source['proposed_logical_parse_label'], ordinal=selected['function'],
                            name_span=selected['function_span'], name=row['private_entry'])
            deps = deepcopy(base['base']); deps.update(deepcopy(row['dependency_values']))
            _need(set(row['dependency_values']) == set(base['variable_keys']), 'manual-inventory')
            reference = row['fact_reference']
            _same(reference, dict(file='ORIGINAL-POSITIVES.json', record_id=row['manual_id'],
                                  field='expected_facts'), 'manual-inventory')
            result = deepcopy(base['result_base'])
            result.update(facts=deepcopy(records[reference['record_id']][reference['field']]), dependencies=deps)
            reply = deepcopy(data['HEADERS.json']['by_mode'][str(row['mode'])]); reply['result'] = result
            self._requests[name] = _framing(row['request'], row['expected_request_framing'])
            self._replies[name] = _framing(reply, row['expected_reply_framing'])
            self._contexts[name] = (source['source_utf8'], _wire(function), _body_offsets(source['source_utf8'], function))

    def _actor(self, actor):
        _need(type(actor) is str and actor in ACTORS, 'actor-selection')
        return actor

    def expected_request(self, actor):
        return observation._json(self._requests[self._actor(actor)])

    def expected_reply(self, actor):
        return observation._json(self._replies[self._actor(actor)])

    def receive(self, actor, *, sent_request, returncode, stdout, stderr):
        actor = self._actor(actor)
        request, expected = self.expected_request(actor), self.expected_reply(actor)
        _same(sent_request, request, 'request-association')
        source, function_raw, body_offsets = self._contexts[actor]
        try:
            facts = observation.receive_observation(
                expected_header={k:v for k,v in expected.items() if k != 'result'},
                expected_dependencies=expected['result']['dependencies'],
                function=observation._json(function_raw), selection=request['selection'],
                source=source, body_offsets=body_offsets, returncode=returncode, stdout=stdout, stderr=stderr,
                max_bindings=expected['result']['dependencies']['limits']['max_bindings'])
            observation._same(observation._json(stdout), expected, 'fixture-reply')
        except observation.ObservationError as error:
            raise ReaderError(error.reason) from error
        return facts
