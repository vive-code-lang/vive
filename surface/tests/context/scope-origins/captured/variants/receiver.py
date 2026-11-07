# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Closed saved-W receiver for three trusted variants; no launch/import authority."""
from copy import deepcopy
import hashlib
import json
from pathlib import Path
import re

HERE = 'surface/tests/context/scope-origins/captured/variants/'
PACKET_GIT = '46cc118a007ea80d7441b9b8a3370b8d8bc7ea2f'
IDENTITIES_GIT = 'f35ea7bc7abde3e5be81272e723cff0832e41cf5'
IDENTITIES_BLOB = '293005d09872ba50f1e5ce9a33b249552eccf31c'
OBJECTS = {
    'CASES.json': '4897e77db04fb7a5d2892bc23023df2e2b189317',
    'POSITIVES.json': '7be2a6df33581d7c2fd7f9133f7df1064dbf75b4',
    'VALIDATION.json': '4b560cd160c4720d96e8edd16a6902043e725b82',
    'FREEZE.json': 'a5d6691771fcf775734f82a84e4c5d482f6636b1',
}
VARIANTS = ('N04-absolute-label', 'N04-omitted-trace', 'N08-closed-session')
SLOTS = dict(zip(VARIANTS, (
    '$ROOT_APPROVED_N04_ABSOLUTE_LABEL_INSTALLATION',
    '$ROOT_APPROVED_N04_OMITTED_TRACE_INSTALLATION',
    '$ROOT_APPROVED_N08_CLOSED_SESSION_INSTALLATION')))
CASE_ROOT = '/tmp/vive-origin-trusted-variants-20261107-01'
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
    """Ordered, type-sensitive JSON comparison without recursive graph walks."""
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


def keys(value, expected, reason):
    need(type(value) is dict and set(value) == set(expected), reason)


def pinned(path, digest):
    raw = path.read_bytes()
    need(blob(raw) == digest, 'trusted-input-object')
    return strict_json(raw)


class Receiver:
    def __init__(self, root):
        directory = Path(root).resolve(strict=True) / HERE
        data = {name: pinned(directory / name, digest) for name, digest in OBJECTS.items()}
        cases, positives = data['CASES.json'], data['POSITIVES.json']
        same(cases['scope'], ['N04/absolute-label', 'N04/omitted-trace', 'N08/closed-session'], 'trusted-case-inventory')
        same([row['id'] for row in cases['variants']], list(VARIANTS), 'trusted-case-inventory')
        self._cases = {row['id']: row for row in cases['variants']}
        self._positives = {row['id']: row for row in positives['records']}
        same(list(self._positives), ['before/worker/2', 'shadow/run/5'], 'trusted-positive-inventory')
        need(positives['approved_case_root'] is None and positives['proposed_case_root'] == CASE_ROOT,
             'trusted-path-proposal')
        same([row['installation'] for row in cases['actor_order'] if row['kind'] == 'fault'], [None] * 6,
             'frozen-null-gates')
        self._wire = cases['wire']
        identities = pinned(directory / 'identities.json', IDENTITIES_BLOB)
        same(identities['schema'], 'vive-origin-variant-profile-identities/1', 'identity-selection')
        same(identities['recipe'], dict(git='b9080f6f515b00d686b8f7a16069bbf5192f1f85',
            path=HERE + 'installation.py', blob='1ba17b8a15638775732f5f9f63b3ddd09bcd1dcc'), 'identity-selection')
        same([row['variant'] for row in identities['profiles']], list(VARIANTS), 'identity-selection')
        same([identities[key] for key in ('source_encoding', 'installations_written', 'workers_executed')],
             [False, False, 0], 'source-only-identity-selection')
        self._identities = {}
        for row, source_bytes in zip(identities['profiles'], (493257, 493187, 493283)):
            need(type(row['installation']) is str and re.fullmatch('[0-9a-f]{40}', row['installation']), 'identity-selection')
            same([row['approval_git'], row['approval_path'], row['member_count'], row['compiler_count'], row['source_bytes']],
                 ['ce2dcb39b0e3e3c4d673e12b971c1076ceb06590', HERE + 'approvals/' + row['variant'] + '.json',
                  43, 39, source_bytes], 'identity-selection')
            self._identities[row['variant']] = row['installation']
        for variant in VARIANTS:
            row = self._cases[variant]
            for field, value in row['future_approval_gates'].items():
                if field != 'policy':
                    need(value is None, 'frozen-null-gates')
            for mode in ('0', '1'):
                template = row['expected_by_mode'][mode]
                same(template['unfulfilled_slots'], [SLOTS[variant]], 'named-identity-slot')
                same(template['expected_outer_template']['installation'], SLOTS[variant], 'named-identity-slot')
                # A slot is authority only at that one outer installation field.
                todo = [((), template['expected_outer_template'])]
                locations = []
                while todo:
                    path, value = todo.pop()
                    if type(value) is dict:
                        todo.extend((path + (key,), item) for key, item in value.items())
                    elif type(value) is list:
                        todo.extend((path + (number,), item) for number, item in enumerate(value))
                    elif type(value) is str and value.startswith('$ROOT_APPROVED_'):
                        locations.append(list(path))
                same(locations, [['installation']], 'named-identity-slot')

    def _case(self, variant):
        need(type(variant) is str and variant in self._cases, 'variant-selection')
        return self._cases[variant]

    def expected_request(self, variant):
        row = self._case(variant)
        return deepcopy(self._positives[row['positive_anchor']]['request'])

    def expected_reply(self, variant, mode, kind):
        row = self._case(variant)
        need(type(mode) is int and mode in (0, 1), 'mode-selection')
        need(type(kind) is str and kind in ('healthy', 'fault'), 'kind-selection')
        if kind == 'healthy':
            return deepcopy(self._positives[row['positive_anchor']]['expected_by_mode'][str(mode)]['expected_outer'])
        expected = deepcopy(row['expected_by_mode'][str(mode)]['expected_outer_template'])
        need(expected['installation'] == SLOTS[variant], 'named-identity-slot')
        expected['installation'] = self._identities[variant]
        return expected

    def receive(self, variant, mode, kind, *, sent_request, returncode, stdout, stderr):
        expected = self.expected_reply(variant, mode, kind)
        same(sent_request, self.expected_request(variant), 'request-association')
        need(type(returncode) is int and returncode == 0 and type(stderr) is bytes and stderr == b'', 'process-result')
        need(type(stdout) is bytes and len(stdout) <= MAX_WIRE_BYTES, 'wire-budget')
        need(stdout.endswith(b'\n') and stdout.count(b'\n') == 1, 'wire-framing')
        actual = strict_json(stdout)
        keys(actual, self._wire['all_outer_keys_exact'], 'outer-shape')
        for field in ('status', 'installation', 'configured_members'):
            same(actual[field], expected[field], 'capture-identity')
        same(actual['runtime'], expected['runtime'], 'runtime')
        same(actual['loaded_members'], expected['loaded_members'], 'loaded-members')
        if kind == 'fault':
            keys(actual['result'], self._wire['fault_result_keys_exact'], 'fault-result-shape')
            same(actual['result'], expected['result'], 'fault-result')
        else:
            keys(actual['result'], expected['result'], 'healthy-result-shape')
            for field in ('status', 'query_admission', 'core_admission', 'public_basis'):
                same(actual['result'][field], expected['result'][field], 'result-authority')
            same(actual['result']['facts'], expected['result']['facts'], 'facts')
            same(actual['result']['dependencies'], expected['result']['dependencies'], 'dependencies')
        return actual
