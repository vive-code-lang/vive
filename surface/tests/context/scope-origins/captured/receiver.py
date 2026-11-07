"""Positive-only saved scoped-origin observer receiver; no launcher or language import.

Root's fixed external records supply requests and complete runtime expectations.
This reader checks a complete W before returning a focused full-fact copy. It is
not a public revision basis, launch approval or the queued 13-group qualification.
"""
from dataclasses import dataclass
import hashlib
import json
from pathlib import Path, PurePosixPath

HERE = 'surface/tests/context/scope-origins/captured/'
SOURCE_APPROVAL_GIT = '29ceb84e8f7352fdcfb1dfd5069b660d1dec589c'
SOURCE_APPROVAL_BLOB = '86beba47be8d0527f4b827c1cded92b6558d9323'
RUNTIME_SELECTION_GIT = '91018afd83d47c70610454e6e961c6d5bd267aed'
RUNTIME_SELECTION_BLOB = 'e075bb250e9d4d690d1dba2461a3d4c7704c2039'
PACKET_OBJECTS = {
    'CONTRACT.md': '143383b1928c28e3ffb6cf289c26ac23098bd877',
    'FACTS.json': 'ec3c19bb763735478d87ea6439c626f4cb8547bb',
    'PROVIDER.json': '58cd334ea3f396f7c7cdb41bc7c680a9536f9071',
    'QUERY.json': '3dc95fa0f8700f021173e97d300e007364de6e3a',
    'ENVELOPE.json': '548f60fe0c84cd5818c506db495e1eb6c93f090f',
    'PACKET.json': 'e3e21e9aa125cc2eec64dc02a2ac95ec57894382',
}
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


def canonical(value, *, ascii=False):
    return json.dumps(value, sort_keys=True, separators=(',', ':'), ensure_ascii=ascii,
                      allow_nan=False).encode('utf-8')


def strict_json(raw):
    def pairs(rows):
        result = {}
        for key, value in rows:
            need(key not in result, 'json-profile')
            result[key] = value
        return result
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
    """Type-sensitive, ordered comparison without recursive container equality."""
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


def pinned(path, expected_blob):
    raw = path.read_bytes()
    need(blob(raw) == expected_blob, 'trusted-input-object')
    return raw


def absolute(value):
    need(type(value) is str and value.startswith('/') and not value.startswith('//')
         and '\0' not in value and str(PurePosixPath(value)) == value
         and '..' not in PurePosixPath(value).parts, 'selected-path')
    return value


@dataclass(frozen=True)
class ValidatedObservation:
    case_id: str
    mode: int
    source_blob: str
    wire: bytes

    def facts(self):
        """Fresh focused full-fact data, after the complete immutable W passed."""
        return strict_json(self.wire)['result']['facts']


class Receiver:
    def __init__(self, root):
        self.root = Path(root).resolve(strict=True)
        directory = self.root / HERE
        data = {name: pinned(directory / name, identity) for name, identity in PACKET_OBJECTS.items()}
        self._cases = {row['id']: row for row in strict_json(data['FACTS.json'])['records']}
        self._provider = strict_json(data['PROVIDER.json'])
        self._query = strict_json(data['QUERY.json'])
        self._envelope = strict_json(data['ENVELOPE.json'])
        packet = strict_json(data['PACKET.json'])
        same(list(self._cases), packet['positive_ids'], 'trusted-case-inventory')
        need(len(self._cases) == 8, 'trusted-case-inventory')
        self._approval = strict_json(pinned(directory / 'approval.json', SOURCE_APPROVAL_BLOB))
        self._selected = strict_json(pinned(directory / 'runtime-selection.json', RUNTIME_SELECTION_BLOB))
        selected = self._selected
        keys(selected, ('schema', 'purpose', 'source_approval', 'installation_recipe', 'bootstrap',
                        'case_root', 'interpreter', 'environment', 'runtimes', 'query', 'observation', 'limits'),
             'runtime-selection')
        same(selected['schema'], 'vive-scoped-origin-runtime-selection/1', 'runtime-selection')
        same(selected['source_approval'], dict(git=SOURCE_APPROVAL_GIT, path=HERE + 'approval.json',
                                              bytes=15970, blob=SOURCE_APPROVAL_BLOB), 'runtime-selection')
        same(selected['bootstrap'], self._approval['bootstrap'], 'runtime-selection')
        absolute(selected['case_root'])
        for field in ('invocation', 'canonical'):
            absolute(selected['interpreter'][field])
        same(selected['environment'], dict(PATH='/usr/sbin:/usr/bin:/bin', LC_ALL='C.UTF-8', TZ='UTC'),
             'runtime-selection')
        keys(selected['runtimes'], ('0', '1'), 'runtime-selection')
        runtime_keys = self._envelope['success']['runtime']
        for mode in (0, 1):
            runtime = selected['runtimes'][str(mode)]
            keys(runtime, runtime_keys, 'runtime-selection')
            same([runtime[key] for key in ('implementation', 'isolated', 'no_site', 'dont_write_bytecode', 'optimize')],
                 ['cpython', 1, 1, 1, mode], 'runtime-selection')
        same([selected['query']['artifact']['blob'], selected['query']['artifact']['bytes'],
              selected['query']['build_record']['blob'], selected['query']['historical_build'],
              selected['query']['historical_Core_tree']],
             [self._query['artifact']['blob'], self._query['artifact']['bytes'], self._query['build_record_blob'],
              self._query['build_revision'], self._query['Core_tree_at_build']], 'runtime-selection')
        approval = self._approval
        need(type(approval['member_count']) is int and approval['member_count'] == len(approval['members']) == 43
             and type(approval['source_bytes']) is int and approval['source_bytes'] == 493257, 'source-approval')
        profile = dict(schema='vive-captured-profile/1', namespaces=approval['namespaces'],
                       entrypoint=approval['entrypoint'], members=[dict(module=row['module'], path=row['logical'],
                       package=row['package'], blob=row['blob']) for row in approval['members']])
        self._installation = blob(canonical(profile, ascii=True))
        self._objects = sorted([[row['module'], row['blob']] for row in approval['members']])
        loaded = self._envelope['success']['loaded_members']
        need(len(loaded) == len(set(loaded)) == 37 and loaded == sorted(loaded)
             and set(loaded) <= {row[0] for row in self._objects}, 'trusted-loaded-inventory')
        self._artifact = self._selected_file('artifact')
        self._record = self._selected_file('build_record')

    def _selected_file(self, kind):
        relative = self._selected['query'][kind]['path']
        need(type(relative) is str and not PurePosixPath(relative).is_absolute()
             and str(PurePosixPath(relative)) == relative and '..' not in PurePosixPath(relative).parts,
             'selected-path')
        return absolute(str(self.root / relative))

    def _case(self, case_id):
        need(type(case_id) is str and case_id in self._cases, 'case-selection')
        return self._cases[case_id]

    def expected_request(self, case_id):
        row = self._case(case_id)
        case_root = self._selected['case_root']
        source = row['source']['requested'].replace('$CASE_ROOT', case_root)
        return strict_json(canonical(dict(schema=self._envelope['request']['schema'], source=absolute(source),
            provider=absolute(case_root + '/providers/reader.vive'), artifact=self._artifact,
            build_record=self._record, selection=row['request_selection'], **({'limits': row['limits']} if row['limits'] else {}))))

    def expected_reply(self, case_id, mode):
        """Independent expectation data only; this creates no observed reply."""
        need(type(mode) is int and mode in (0, 1), 'mode-selection')
        row, request = self._case(case_id), self.expected_request(case_id)
        source, provider, selected = row['source'], self._provider, self._selected
        source_name = source['canonical_entry'].replace('$CASE_ROOT', selected['case_root'])
        deps = dict(kind='internal-captured-scope-origins-dependencies/1', public_revision=False,
            capture=dict(installation=self._installation, member_count=43, source_bytes=493257,
                compiler_revision='5408a710bedab77964115d64e59d782ee22d65cc', objects=self._objects),
            source=dict(requested=request['source'], canonical_entry=source_name,
                files=[dict(logical=source_name, canonical=source_name, bytes=source['bytes'], blob=source['blob'])]),
            provider=dict(requested=request['provider'], canonical_entry=request['provider'],
                files=[dict(canonical=request['provider'], bytes=provider['source']['bytes'], blob=provider['source']['blob'])],
                interface_blob=provider['interface_canonical_blob'], interface_bytes=provider['interface_canonical_bytes']),
            query=dict(artifact_blob=self._query['artifact']['blob'], artifact_bytes=self._query['artifact']['bytes'],
                build_record_blob=self._query['build_record_blob'], historical_build=self._query['build_revision'],
                historical_Core_tree=self._query['Core_tree_at_build'], checked_queries=2,
                requested_artifact=request['artifact'], requested_build_record=request['build_record'],
                authority='captured profile literals; same sealed read-only FD for both queries'),
            selection=request['selection'], source_profile='readonly-bytes',
            source_graph_limits=dict(modules=32, bytes=262144, depth=16, per_file_bytes=65536),
            limits={**self._envelope['request']['limits'], **row['limits']},
            anchor=str(PurePosixPath(source_name).parent),
            origins=dict(kind='internal-scope-origins/1', trace_authored_origins=True,
                         parse_source_name=source['logical_parse_name'], checked_source_profile='control'),
            trust='Separate trusted loader/bootstrap, Python/stdlib, kernel exec/seals, dynamic runtime and source filesystem; '
                  'historical build assertion is not source equivalence; no public basis or runtime/native theorem')
        reply = dict(status='ok', installation=self._installation, runtime=selected['runtimes'][str(mode)],
            configured_members=43, loaded_members=self._envelope['success']['loaded_members'],
            result=dict(status='collected-internal-captured-bridge', facts=row['expected_facts'], dependencies=deps,
                        query_admission='checked-provider-observations', core_admission='not-run', public_basis=False))
        return strict_json(canonical(reply))

    def receive_success(self, case_id, mode, *, sent_request, returncode, stdout, stderr):
        same(sent_request, self.expected_request(case_id), 'request-association')
        need(type(returncode) is int and returncode == 0 and type(stderr) is bytes and stderr == b'', 'process-result')
        need(type(stdout) is bytes and len(stdout) <= MAX_WIRE_BYTES, 'wire-budget')
        need(stdout.endswith(b'\n') and stdout.count(b'\n') == 1, 'wire-framing')
        actual, expected = strict_json(stdout), self.expected_reply(case_id, mode)
        keys(actual, self._envelope['success_outer_exact_keys'], 'outer-shape')
        for field in ('status', 'installation', 'configured_members'):
            same(actual[field], expected[field], 'capture-identity')
        same(actual['runtime'], expected['runtime'], 'runtime')
        same(actual['loaded_members'], expected['loaded_members'], 'loaded-members')
        keys(actual['result'], self._envelope['success_inner_exact_keys'], 'result-shape')
        for field in ('status', 'query_admission', 'core_admission', 'public_basis'):
            same(actual['result'][field], expected['result'][field], 'result-authority')
        same(actual['result']['facts'], expected['result']['facts'], 'facts')
        same(actual['result']['dependencies'], expected['result']['dependencies'], 'dependencies')
        return ValidatedObservation(case_id, mode, self._case(case_id)['source']['blob'], stdout)
