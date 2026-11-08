# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Sixteen fixed complete-W observations; no launch or public fact authority."""
from copy import deepcopy
import hashlib
import json
from pathlib import Path

HERE = 'surface/tests/context/scope-origins/captured/late/'
PACKET_GIT = '48600144e9b8a93262714b1bdd272506c50aeb72'
IDENTITIES_GIT = 'adf083d78d52d6df2dd0bbe934bcbe1a87992933'
FRAMES_GIT = 'eb07e1acc14156bd2f3ab28f0af7ae3f98938c0d'
# External source addresses document authority; this reader never invokes Git.
OBJECTS = {
    'ACTORS.json': (PACKET_GIT, 36604, 'd8d7340eb0746f4eb71419de23d3218461431c7e'),
    'HEALTHY-W.json': (PACKET_GIT, 144856, 'e8e5cb70ca75da611630ff0aa549924e32e67b0c'),
    'FAULT-W.json': (PACKET_GIT, 31548, 'fa942f724251574f15e9dfc1ef7c7cda78928800'),
    'identities.json': (IDENTITIES_GIT, 4787, 'd2044cf836ca4e916c559d4577c623460d38fc6b'),
    'BOUND-FAULT-W.json': (FRAMES_GIT, 31771, '9bc44b71aeb6b1ef96a42b8a1603088183ba8f71'),
}
CONTROLS = ('N06-source-bytes', 'N07-import-retarget', 'N09-late-module-loader', 'N10-late-single-owner')
ACTOR_IDS = (
    'N06-source-bytes/m0/healthy', 'N06-source-bytes/m0/fault',
    'N06-source-bytes/m1/healthy', 'N06-source-bytes/m1/fault',
    'N07-import-retarget/m0/healthy', 'N07-import-retarget/m0/fault',
    'N07-import-retarget/m1/healthy', 'N07-import-retarget/m1/fault',
    'N09-late-module-loader/m0/healthy', 'N09-late-module-loader/m0/fault',
    'N09-late-module-loader/m1/healthy', 'N09-late-module-loader/m1/fault',
    'N10-late-single-owner/m0/healthy', 'N10-late-single-owner/m0/fault',
    'N10-late-single-owner/m1/healthy', 'N10-late-single-owner/m1/fault',
)
MAX_WIRE_BYTES = 16384


class ReceiverError(ValueError):
    def __init__(self, reason):
        self.reason = reason
        super().__init__(reason)


def need(value, reason):
    if not value:
        raise ReceiverError(reason)


def blob(raw):
    return hashlib.sha1(b'blob ' + str(len(raw)).encode('ascii') + b'\0' + raw).hexdigest()


def strict_json(raw):
    def pairs(rows):
        value = {}
        for key, item in rows:
            need(key not in value, 'json-profile')
            value[key] = item
        return value
    def refuse(unused):
        raise ReceiverError('json-profile')
    try:
        return json.loads(raw.decode('utf-8'), object_pairs_hook=pairs,
                          parse_float=refuse, parse_constant=refuse)
    except ReceiverError:
        raise
    except (ValueError, UnicodeError, RecursionError) as error:
        raise ReceiverError('json-profile') from error


def same(actual, expected, reason):
    """Compare complete JSON trees with exact types, keys and list order."""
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


def pinned(path, size, digest):
    try:
        raw = path.read_bytes()
    except OSError as error:
        raise ReceiverError('trusted-input-object') from error
    need(len(raw) == size and blob(raw) == digest, 'trusted-input-object')
    return strict_json(raw)


class Receiver:
    def __init__(self, root):
        directory = Path(root).resolve(strict=True) / HERE
        data = {name: pinned(directory / name, size, digest)
                for name, (_, size, digest) in OBJECTS.items()}
        actors = data['ACTORS.json']['actors']
        same([row['id'] for row in actors], list(ACTOR_IDS), 'trusted-actor-inventory')
        self._actors = {row['id']: row for row in actors}
        pairs = [row['pair'] for row in actors if row['kind'] == 'healthy']
        for name in ('HEALTHY-W.json', 'FAULT-W.json', 'BOUND-FAULT-W.json'):
            same([row['pair'] for row in data[name]['records']], pairs, 'trusted-reply-inventory')
        healthy = {row['pair']: row for row in data['HEALTHY-W.json']['records']}
        templates = {row['pair']: row for row in data['FAULT-W.json']['records']}
        faults = {row['pair']: row for row in data['BOUND-FAULT-W.json']['records']}
        identities = data['identities.json']
        same([row['id'] for row in identities['rows']], list(CONTROLS), 'trusted-identity-selection')
        selected = {row['id']: row for row in identities['rows']}
        same(data['BOUND-FAULT-W.json']['manual_revision'], PACKET_GIT, 'trusted-template-binding')
        same(data['BOUND-FAULT-W.json']['identity_revision'], IDENTITIES_GIT, 'trusted-template-binding')
        self._replies = {}
        for actor in actors:
            pair, kind = actor['pair'], actor['kind']
            same(actor['id'], pair + '/' + kind, 'trusted-actor-inventory')
            same(healthy[pair]['request'], actor['request'], 'trusted-request-association')
            row = healthy[pair] if kind == 'healthy' else faults[pair]
            same(row['mode'], actor['mode'], 'trusted-reply-association')
            if kind == 'healthy':
                same([row['returncode'], row['stderr']], [0, ''], 'trusted-reply-association')
                same(row['W']['installation'], actor['installation_identity'], 'trusted-identity-selection')
            else:
                same([row['expected_returncode'], row['expected_stderr']], [0, ''], 'trusted-reply-association')
                need(actor['installation_identity'] is None, 'historical-null-slot')
                template = deepcopy(templates[pair]['W_template'])
                need(template['installation'] is None, 'historical-null-slot')
                identity = selected[actor['control']]['installation_identity']
                same(row['selected_profile_identity'], identity, 'trusted-identity-selection')
                same(row['source_approval'], selected[actor['control']]['source_approval'], 'trusted-identity-selection')
                template['installation'] = identity
                same(row['W'], template, 'trusted-template-binding')
            self._replies[actor['id']] = row['W']

    def _actor(self, actor_id):
        need(type(actor_id) is str and actor_id in self._actors, 'actor-selection')
        return self._actors[actor_id]

    def expected_request(self, actor_id):
        return deepcopy(self._actor(actor_id)['request'])

    def expected_reply(self, actor_id):
        self._actor(actor_id)
        return deepcopy(self._replies[actor_id])

    def receive(self, actor_id, *, sent_request, returncode, stdout, stderr):
        actor = self._actor(actor_id)
        same(sent_request, actor['request'], 'request-association')
        need(type(returncode) is int and returncode == 0 and type(stderr) is bytes and stderr == b'', 'process-result')
        need(type(stdout) is bytes and len(stdout) <= MAX_WIRE_BYTES, 'wire-budget')
        need(stdout.endswith(b'\n') and stdout.count(b'\n') == 1, 'wire-framing')
        actual = strict_json(stdout)
        same(actual, self._replies[actor_id], 'reply-association')
        if actor['kind'] == 'fault':
            return None
        return deepcopy(actual['result']['facts'])
