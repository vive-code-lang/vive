"""Fixed ordinary-fault saved-data reader; no launcher or language imports.

Requests retain the frozen intentional float. Responses keep the integer JSON
profile. Root separately owns controller/target approval and old-corpus controls.
"""
from dataclasses import dataclass
import hashlib
import json
import math
from pathlib import Path, PurePosixPath

HERE = 'surface/tests/context/scope-origins/captured/'
ORDINARY = HERE + 'ordinary/'
SELECTION_GIT = 'b6b5c860df77c72e9ce0717cc9049b54f45ad6d5'
SELECTION_BLOB = 'e5f9333da27262261736e4968d9074dc1c09b7f4'
FREEZE_BLOB = '2be01e2f14008b2eb5128746f4d9a06bf4c10721'
TRANSPORT_GIT = '46cff39dce4bcf35f00d370b64d4aa16aa59b1d2'
TRANSPORT_BLOB = '9ebfa535715f4a11695e1fa30e600beaa2ed59a6'
DIAGNOSTIC_GIT = '1042c47d8c1857ad08fb032c5a4d10f46512feef'
DIAGNOSTIC_BLOB = '959c4525ccdd4ff5ffbddd54a2ca0f6a306d3acd'
BASE_OBJECTS = {
    'FACTS.json': 'ec3c19bb763735478d87ea6439c626f4cb8547bb',
    'PROVIDER.json': '58cd334ea3f396f7c7cdb41bc7c680a9536f9071',
    'ENVELOPE.json': '548f60fe0c84cd5818c506db495e1eb6c93f090f',
    'approval.json': '86beba47be8d0527f4b827c1cded92b6558d9323',
    'runtime-selection.json': 'e075bb250e9d4d690d1dba2461a3d4c7704c2039',
}
MAX_WIRE = 16384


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


def decode_json(raw, *, request=False):
    def pairs(rows):
        result = {}
        for key, value in rows:
            need(key not in result, 'json-profile')
            result[key] = value
        return result
    def number(text):
        need(request, 'json-profile')
        value = float(text)
        need(math.isfinite(value), 'json-profile')
        return value
    def refuse(unused):
        raise ReaderError('json-profile')
    try:
        return json.loads(raw.decode('utf-8'), object_pairs_hook=pairs,
                          parse_float=number, parse_constant=refuse)
    except ReaderError:
        raise
    except (ValueError, UnicodeError, RecursionError) as error:
        raise ReaderError('json-profile') from error


def request_json(raw):
    """Decode request data without converting the intentional 11.0 to integer."""
    return decode_json(raw, request=True)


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
            need(right is None or type(right) in (str, int, bool, float), reason)
            if type(right) is float:
                need(math.isfinite(left) and math.isfinite(right), reason)
            need(left == right, reason)


def copy_data(value):
    # Requests are trusted finite frozen data, and this copy preserves floats.
    return request_json(canonical(value))


def pinned(path, identity, size=None):
    raw = path.read_bytes()
    need(blob(raw) == identity and (size is None or len(raw) == size), 'trusted-input-object')
    return raw


def frame(stdout, stderr, maximum):
    need(type(stdout) is bytes and len(stdout) <= maximum, 'wire-budget')
    need(type(stderr) is bytes and stderr == b'', 'process-stderr')
    need(stdout.endswith(b'\n') and stdout.count(b'\n') == 1, 'wire-framing')


@dataclass(frozen=True)
class WorkerObservation:
    case_id: str
    mode: int
    wire: bytes
    success: bool

    def facts(self):
        need(self.success is True, 'no-facts')
        return decode_json(self.wire)['result']['facts']


@dataclass(frozen=True)
class CalibrationObservation:
    calibration_id: str
    rc: int
    stdout: bytes
    stderr: bytes


class Reader:
    def __init__(self, root):
        self.root = Path(root).resolve(strict=True)
        directory = self.root / ORDINARY
        self._selection = decode_json(pinned(directory / 'selection.json', SELECTION_BLOB))
        self._transport = decode_json(pinned(directory / 'calibration-transport.json', TRANSPORT_BLOB))
        same(self._transport['schema'], 'vive-scoped-origin-calibration-transport/1', 'transport-selection')
        same(self._transport['selection'], dict(git=SELECTION_GIT, path=ORDINARY + 'selection.json',
                                             blob=SELECTION_BLOB), 'transport-selection')
        same(self._transport['owned_image']['path'], self._selection['case_root'] + '/query/calibration.elf',
             'transport-selection')
        same(self._selection['schema'], 'vive-scoped-origin-ordinary-fault-selection/1', 'selection')
        same(self._selection['packet'], dict(git='245e7c635ac024ddeac9c83f07a0d24c09735050',
             path=ORDINARY + 'FREEZE.json', bytes=5158, blob=FREEZE_BLOB), 'selection')
        freeze = decode_json(pinned(directory / 'FREEZE.json', FREEZE_BLOB, 5158))
        raw = {}
        for row in freeze['files']:
            name = row['path']
            need(type(name) is str and not PurePosixPath(name).is_absolute()
                 and '..' not in PurePosixPath(name).parts, 'trusted-input-path')
            raw[name] = pinned(directory / name, row['blob'], row['bytes'])
        self._raw = raw
        # CASES alone intentionally contains a finite request float.
        cases = request_json(raw['CASES.json'])
        self._positives = {row['id']: row for row in cases['positives']}
        self._cases = {row['id']: row for row in cases['positives'] + cases['negative_workers']}
        need(len(self._positives) == 4 and len(self._cases) == 20, 'case-inventory')
        same(cases['fault_root'], self._selection['case_root'], 'case-root')
        self._stages = decode_json(raw['STAGES.json'])
        self._calibrations = decode_json(raw['CALIBRATION.json'])
        self._calibration_rows = {row['id']: row for row in self._calibrations['actors']}
        need(len(self._calibration_rows) == 2, 'calibration-inventory')
        self._diagnostic = decode_json(pinned(directory / 'calibration-diagnostic.json', DIAGNOSTIC_BLOB))
        same(self._diagnostic['schema'], 'vive-scoped-origin-calibration-diagnostic/1', 'diagnostic-selection')
        same(self._diagnostic['original_calibration'], self._transport['original_calibration'], 'diagnostic-selection')
        same(self._diagnostic['calibration_id'], 'C-bogus-Core65', 'diagnostic-selection')
        same(self._calibration_rows['C-bogus-Core65']['expected_stderr'],
             self._diagnostic['old_expected_stderr'], 'diagnostic-selection')
        base = {name: decode_json(pinned(self.root / HERE / name, identity))
                for name, identity in BASE_OBJECTS.items()}
        self._facts = {row['id']: row for row in base['FACTS.json']['records']}
        self._provider, self._envelope = base['PROVIDER.json'], base['ENVELOPE.json']
        self._approval, self._runtime = base['approval.json'], base['runtime-selection.json']
        for selected, name in (('source_approval', 'approval.json'), ('original_runtime', 'runtime-selection.json')):
            record = self._selection[selected]
            same(record['blob'], BASE_OBJECTS[name], 'selection')
            same(record['path'], HERE + name, 'selection')
        same(self._selection['installation']['identity'], self._stages['installation'], 'selection')
        need(self._selection['installation']['member_count'] == 43
             and self._selection['installation']['source_bytes'] == 493257, 'selection')
        self._objects = sorted([[row['module'], row['blob']] for row in self._approval['members']])
        need(len(self._objects) == 43 and len(self._stages['L17']) == 17
             and len(self._stages['L37']) == 37, 'selection')

    def case_ids(self):
        return tuple(self._cases)

    def positive_ids(self):
        return tuple(self._positives)

    def worker_case(self, case_id):
        need(type(case_id) is str and case_id in self._cases, 'case-selection')
        return copy_data(self._cases[case_id])

    def expected_request(self, case_id):
        request = self.worker_case(case_id)['request']
        for name in ('artifact', 'build_record'):
            value = request[name]
            if value.startswith('$VIVE_ROOT/'):
                request[name] = str(self.root) + value[len('$VIVE_ROOT'):]
        return request

    def _positive(self, case_id):
        row, request = self._positives[case_id], self.expected_request(case_id)
        fact = self._facts[row['fact']]
        source, provider = request['source'], request['provider']
        raw = self._raw[row['fixture']]
        dependencies = dict(kind='internal-captured-scope-origins-dependencies/1', public_revision=False,
            capture=dict(installation=self._stages['installation'], member_count=43, source_bytes=493257,
                compiler_revision='5408a710bedab77964115d64e59d782ee22d65cc', objects=self._objects),
            source=dict(requested=source, canonical_entry=source,
                files=[dict(logical=source, canonical=source, bytes=len(raw), blob=blob(raw))]),
            provider=dict(requested=provider, canonical_entry=provider,
                files=[dict(canonical=provider, bytes=self._provider['source']['bytes'], blob=self._provider['source']['blob'])],
                interface_blob=self._provider['interface_canonical_blob'], interface_bytes=self._provider['interface_canonical_bytes']),
            query=dict(artifact_blob='720751b17e2af30bb204c480952f007eec9962aa', artifact_bytes=37839408,
                build_record_blob='94f750fb6cdd88930206e962e282fb6b2fd83474',
                historical_build='540c6c0c66f4e9baa93104aa3425f636ea90939b',
                historical_Core_tree='babafb062254710ec3592f853e8a8a4b1271777b', checked_queries=2,
                requested_artifact=request['artifact'], requested_build_record=request['build_record'],
                authority='captured profile literals; same sealed read-only FD for both queries'),
            selection=request['selection'], source_profile='readonly-bytes',
            source_graph_limits=dict(modules=32, bytes=262144, depth=16, per_file_bytes=65536),
            limits={**self._envelope['request']['limits'], **request.get('limits', {})},
            anchor=str(PurePosixPath(source).parent),
            origins=dict(kind='internal-scope-origins/1', trace_authored_origins=True,
                         parse_source_name=fact['source']['logical_parse_name'], checked_source_profile='control'),
            trust='Separate trusted loader/bootstrap, Python/stdlib, kernel exec/seals, dynamic runtime and source filesystem; '
                  'historical build assertion is not source equivalence; no public basis or runtime/native theorem')
        return dict(status='collected-internal-captured-bridge', facts=fact['expected_facts'], dependencies=dependencies,
                    query_admission='checked-provider-observations', core_admission='not-run', public_basis=False)

    def expected_worker(self, case_id, mode):
        need(type(mode) is int and mode in (0, 1), 'mode-selection')
        row = self.worker_case(case_id)
        if row.get('expected_outer_exit') == 2:
            return decode_json(row['expected_outer']['stdout'].encode('utf-8'))
        positive = case_id in self._positives
        result = self._positive(case_id) if positive else row['expected_inner']
        loaded = self._stages['L37' if positive else row['expected_loaded_set']]
        return copy_data(dict(status='ok', installation=self._stages['installation'],
            runtime=self._runtime['runtimes'][str(mode)], configured_members=43, loaded_members=loaded, result=result))

    def receive_worker(self, case_id, mode, *, sent_request, rc, stdout, stderr):
        frame(stdout, stderr, MAX_WIRE)  # Entire W admission precedes parsing/focus.
        row = self.worker_case(case_id)
        same(sent_request, self.expected_request(case_id), 'request-association')
        expected_rc = row.get('expected_outer_exit', 0)
        need(type(rc) is int and rc == expected_rc, 'process-exit')
        expected = self.expected_worker(case_id, mode)
        if expected_rc == 2:
            need(stdout == row['expected_outer']['stdout'].encode('utf-8') and len(stdout) == 52,
                 'budget-frame')
        else:
            same(decode_json(stdout), expected, 'worker-envelope')
        return WorkerObservation(case_id, mode, stdout, case_id in self._positives)

    def expected_calibration(self, calibration_id):
        need(type(calibration_id) is str and calibration_id in self._calibration_rows, 'calibration-selection')
        value = copy_data(self._calibration_rows[calibration_id])
        # Only this field changes under the separately pinned transport addendum.
        # The bad diagnostic has its own separately pinned source-review addendum.
        value['argv'][0] = self._transport['owned_image']['path']
        if calibration_id == self._diagnostic['calibration_id']:
            value['expected_stderr'] = self._diagnostic['expected_stderr']
        value['cwd'] = self._calibrations['cwd']
        value['environment'] = copy_data(self._calibrations['environment'])
        return value

    def receive_calibration(self, calibration_id, *, argv, cwd, environment, rc, stdout, stderr):
        expected = self.expected_calibration(calibration_id)
        bounds = self._calibrations['bounds']
        need(type(stdout) is bytes and len(stdout) <= bounds['stdout_bytes']
             and type(stderr) is bytes and len(stderr) <= bounds['stderr_bytes'], 'calibration-budget')
        same(argv, expected['argv'], 'calibration-invocation')
        same(cwd, expected['cwd'], 'calibration-invocation')
        same(environment, expected['environment'], 'calibration-invocation')
        need(type(rc) is int and rc == expected['expected_exit'], 'calibration-exit')
        need(stderr == expected['expected_stderr'].encode('utf-8'), 'calibration-stderr')
        if rc == 0:
            frame(stdout, stderr, bounds['stdout_bytes'])
            same(decode_json(stdout), expected['expected_snapshot'], 'calibration-snapshot')
        else:
            need(stdout == expected['expected_stdout'].encode('utf-8'), 'calibration-stdout')
        return CalibrationObservation(calibration_id, rc, stdout, stderr)

    def old_corpus_spec(self):
        """Data-only delegation; no old reader import, corpus read or path rewriting."""
        return copy_data(dict(receiver=self._selection['original_receiver'],
            corpus=self._selection['original_corpus'],
            N05=decode_json(self._raw['N05-ASSOCIATION.json']),
            N13=decode_json(self._raw['N13-SAVED-DATA.json'])))
