#!/usr/bin/env python3
"""Private ordinary-fault controller draft. No execution approval is implied.

Exactly two direct historical query calibrations precede forty one-shot workers.
The selected old corpus and installation are read only. No compiler imports or
bundle encoder participates; query predictions are distinct from observed exits.
"""
import argparse
import base64
import copy
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import stat
import subprocess
import sys

sys.dont_write_bytecode = True
PUBLIC = 'surface/tests/context/scope-origins/captured/'
HERE = PUBLIC + 'ordinary/'
READER = 'c0cfd19998398ba0b535ae3b0b065fc9826fd6a2'
PACKET = '245e7c635ac024ddeac9c83f07a0d24c09735050'
SELECTION = 'b6b5c860df77c72e9ce0717cc9049b54f45ad6d5'
SELECTION_BLOB = 'e5f9333da27262261736e4968d9074dc1c09b7f4'
TRANSPORT = '46cff39dce4bcf35f00d370b64d4aa16aa59b1d2'
TRANSPORT_BLOB = '9ebfa535715f4a11695e1fa30e600beaa2ed59a6'
DIAGNOSTIC = '1042c47d8c1857ad08fb032c5a4d10f46512feef'
DIAGNOSTIC_BLOB = '959c4525ccdd4ff5ffbddd54a2ca0f6a306d3acd'
PROCESS = 'ce8f679340fcfc4578ff39afe102248c9376bd9c'
PROCESS_PATH = 'surface/tests/cross_layer/processes.py'


def require(value, message):
    if not value:
        raise ValueError(message)


def blob(raw):
    return hashlib.sha1(b'blob ' + str(len(raw)).encode('ascii') + b'\0' + raw).hexdigest()


def request_bytes(value):
    # Deliberately preserve float11.0 and Boolean request fields.
    return json.dumps(value, sort_keys=True, separators=(',', ':'), ensure_ascii=False,
                      allow_nan=False).encode('utf-8') + b'\n'


def identity(value):
    return [value.st_dev, value.st_ino, value.st_size, value.st_mtime_ns, value.st_ctime_ns, value.st_mode]


def inspect_file(path, *, retain=False):
    """Canonical regular-file bytes and identity, without following a late FIFO."""
    require(path.is_absolute() and path == path.resolve(strict=True) and not path.is_symlink(),
            'redirected input: ' + str(path))
    flags = os.O_RDONLY | os.O_CLOEXEC | os.O_NONBLOCK | getattr(os, 'O_NOFOLLOW', 0)
    fd = os.open(path, flags)
    with os.fdopen(fd, 'rb') as stream:
        before = os.fstat(stream.fileno())
        require(stat.S_ISREG(before.st_mode), 'nonregular input: ' + str(path))
        digest = hashlib.sha1(b'blob ' + str(before.st_size).encode('ascii') + b'\0')
        total, chunks = 0, []
        while chunk := stream.read(1024 * 1024):
            digest.update(chunk); total += len(chunk)
            if retain:
                chunks.append(chunk)
        require(identity(os.fstat(stream.fileno())) == identity(before)
                and identity(path.stat()) == identity(before) and total == before.st_size
                and path == path.resolve(strict=True) and not path.is_symlink(), 'input changed during read')
    return dict(bytes=total, blob=digest.hexdigest(), identity=identity(before)), b''.join(chunks) if retain else None


def exact(record, selected):
    require(type(selected['bytes']) is int and record['bytes'] == selected['bytes']
            and record['blob'] == selected['blob'], 'selected object differs')


def tree_stamp(directory):
    if not directory.exists():
        require(not directory.is_symlink(), 'dangling namespace/corpus link')
        return None
    result = {}
    for path in [directory, *sorted(directory.rglob('*'))]:
        require(not path.is_symlink(), 'namespace/corpus symlink: ' + str(path))
        row = path.lstat()
        if stat.S_ISDIR(row.st_mode):
            result[str(path)] = dict(kind='directory', identity=identity(row))
        else:
            stamp, _ = inspect_file(path)
            result[str(path)] = dict(kind='file', **stamp)
    return result


def load(path, raw, name):
    require(name not in sys.modules, 'reused observer module')
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    exec(compile(raw, str(path), 'exec', dont_inherit=True), module.__dict__)
    return module


def derive_fault(raw, specification):
    require(len(raw) == specification['base_bytes'] and blob(raw) == specification['base_blob'],
            'fault derivation base differs')
    operation = specification['operation']
    if operation['kind'] == 'xor-byte':
        offset = operation['offset']
        require(type(offset) is int and 0 <= offset < len(raw)
                and raw[offset] == operation['before'], 'fault byte preimage differs')
        changed = raw[offset] ^ operation['mask']
        require(changed == operation['after'], 'fault byte postimage differs')
        result = raw[:offset] + bytes([changed]) + raw[offset + 1:]
    else:
        require(operation['kind'] == 'append-bytes', 'unknown fixed fault operation')
        result = raw + bytes.fromhex(operation['hex'])
    require(len(result) == specification['result_bytes'] and blob(result) == specification['result_blob'],
            'fault derivation output differs')
    return result


def old_faults(specification, reply):
    """Enumerate only the fixed 156 saved-data changes, never execute a target."""
    changed = copy.deepcopy(reply)
    changed['result']['facts']['live'][0] = copy.deepcopy(changed['result']['facts']['name_resolution']['h'])
    yield 'owner-shadow', changed, specification['expected_owner_shadow_reason']
    for name in specification['descriptor_components']:
        changed = copy.deepcopy(reply); del changed['result']['dependencies'][name]
        yield 'remove-' + name, changed, specification['expected_descriptor_reason']
    for row in specification['descriptor_leaf_operations']:
        changed = copy.deepcopy(reply); parent = changed['result']['dependencies']
        for key in row['path'][:-1]:
            parent = parent[key]
        key = row['path'][-1]; value = parent[key]
        require(type(value).__name__ == row['original_type'], 'old descriptor leaf type differs')
        if row['operation'] == 'not':
            require(type(value) is bool, 'non-Boolean saved operation'); parent[key] = not value
        elif row['operation'] == 'add1':
            require(type(value) is int, 'noninteger saved operation'); parent[key] = value + 1
        else:
            require(row['operation'] == 'append!' and type(value) is str, 'unknown saved operation')
            parent[key] = value + '!'
        yield 'leaf-' + '.'.join(map(str, row['path'])), changed, specification['expected_descriptor_reason']


def check_actor_order(actor, index, plan, calibrations_validated):
    require(len(plan) == 42 and 0 <= index < 42, 'target bound violated')
    expected = plan[index]
    require(all(actor.get(key) == value for key, value in expected.items()), 'target actor order differs')
    require((index < 2 and actor['kind'] == 'calibration')
            or (index >= 2 and actor['kind'] == 'worker' and calibrations_validated == 2),
            'calibrations must validate before workers')


class Controller:
    def __init__(self, args):
        self.root = args.root.resolve(strict=True)
        require(self.root == args.root and (self.root / 'surface/AGENTS.md').is_file(), 'canonical Vive root required')
        self.head = args.source_revision
        require(type(self.head) is str and len(self.head) == 40
                and all(c in '0123456789abcdef' for c in self.head), 'full producing revision required')
        self.out = args.artifacts.absolute()
        require(self.out == self.out.resolve() and self.out.is_relative_to(self.root / '.local/object-model-research')
                and not self.out.exists() and not self.out.is_symlink(), 'fresh owned artifact directory required')
        self.out.mkdir(mode=0o700)
        self.protected, self.external = {}, {}
        self.report = dict(schema='vive-scoped-origin-ordinary-controller/1', status='preparing',
            source_revision=self.head, actors=[], inputs=[], files=[], guards=[], saved_controls=[],
            failures=[], first_failure=None, calibrations_completed=0, calibrations_validated=0,
            workers_completed=0, workers_validated=0, checked_queries_reported=0,
            saved_reader_calls=0, modes={str(mode): dict(completed=0, validated=0, positives=0,
                inner_refusals=0, budget_refusals=0, predicted_query_attempts=0, reported_checked_queries=0)
                for mode in (0, 1)}, observed_inner_worker_query_count=None,
            limits='Selected ordinary subset only. Direct calibration exits are separately observed; worker-child query totals are source predictions, not an inner process observer. No full13/native/client-runtime/editor/public-basis/cost claim.')
        self.save()

    def save(self):
        pending = self.out / 'report.tmp'
        pending.write_text(json.dumps(self.report, indent=2, ensure_ascii=False, allow_nan=False) + '\n')
        pending.replace(self.out / 'report.json')

    def failure(self, stage, error):
        record = dict(stage=stage, type=type(error).__name__, message=str(error))
        if self.report['first_failure'] is None:
            self.report['first_failure'] = record
        self.report['failures'].append(record)
        self.report['status'] = 'failed-ordinary-controller'
        self.save()

    def git(self, *arguments):
        done = subprocess.run(['git', *arguments], cwd=self.root, capture_output=True, timeout=60)
        require(done.returncode == 0 and not done.stderr, 'read-only Git failed')
        return done.stdout

    def source(self, revision, relative, *, current=True):
        raw = self.git('show', revision + ':' + relative)
        if current:
            path = self.root / relative
            record, present = inspect_file(path, retain=True)
            require(present == raw, 'current source differs from fixed Git input: ' + relative)
            self.protected[path] = record
        self.report['inputs'].append(dict(git=revision, path=relative, bytes=len(raw), blob=blob(raw)))
        return raw

    def own(self, path, raw, *, replace=False, mode=0o600):
        require(type(mode) is int and mode in (0o600, 0o700), 'invalid owned file mode')
        require(path.is_absolute() and path == path.resolve()
                and (path.is_relative_to(self.out) or path.is_relative_to(self.case_root)), 'write outside owned roots')
        if replace and path in self.protected:
            require(inspect_file(path)[0] == self.protected[path], 'owned file changed before staging')
        else:
            require(not path.exists() and not path.is_symlink(), 'preexisting owned input')
        path.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
        flags = os.O_WRONLY | os.O_CLOEXEC | os.O_NONBLOCK | getattr(os, 'O_NOFOLLOW', 0)
        replacing = replace and path in self.protected
        flags |= 0 if replacing else os.O_CREAT | os.O_EXCL
        with os.fdopen(os.open(path, flags, 0o600), 'wb') as stream:
            require(stat.S_ISREG(os.fstat(stream.fileno()).st_mode), 'owned output is not regular')
            if replacing:
                require(identity(os.fstat(stream.fileno())) == self.protected[path]['identity'],
                        'owned identity changed before staging')
                stream.truncate(0)
            os.fchmod(stream.fileno(), mode)
            stream.write(raw)
        record, _ = inspect_file(path)
        require(record['bytes'] == len(raw) and record['blob'] == blob(raw)
                and stat.S_IMODE(record['identity'][-1]) == mode, 'owned bytes/mode differ after write')
        self.protected[path] = record
        self.report['files'].append(dict(path=str(path), **record))

    def namespace(self):
        return {name: tree_stamp(self.root / name) for name in
                ('surface/compiler', 'surface/tools', 'surface/__pycache__')}

    def guard(self, label, *, full_external=False):
        require(self.git('rev-parse', 'HEAD').decode().strip() == self.head, 'producing HEAD changed')
        require(self.git('diff', '--no-ext-diff', '--exit-code', 'HEAD', '--') == b'', 'tracked source changed')
        require(self.git('ls-files', '--others', '--exclude-standard') == b'', 'unexpected untracked source')
        if hasattr(self, 'namespace_before'):
            require(self.namespace() == self.namespace_before, 'source namespace/cache changed')
        for path, expected in self.protected.items():
            require(inspect_file(path)[0] == expected, 'protected file identity/bytes changed: ' + str(path))
        for path, expected in self.external.items():
            require(identity(path.stat()) == expected['identity'] and path == path.resolve(strict=True)
                    and not path.is_symlink(), 'external identity changed')
            if full_external:
                require(inspect_file(path)[0] == expected, 'external byte object changed')
        if hasattr(self, 'interpreter_link'):
            logical, previous = self.interpreter_link
            require(identity(logical.lstat()) == previous
                    and str(logical.resolve(strict=True)) == self.runtime['interpreter']['canonical'], 'interpreter link changed')
        if hasattr(self, 'corpus_before'):
            require(tree_stamp(self.corpus) == self.corpus_before, 'original corpus/installation changed')
        self.report['guards'].append(dict(label=label, full_external=full_external))
        self.save()

    def preflight(self):
        self.guard('initial')
        require(Path(__file__).resolve() == self.root / HERE / 'check.py', 'promote controller before execution')
        require(self.git('rev-parse', self.head + ':surface/compiler').decode().strip()
                == '2952ec757b32dd4400be848c45574ddafba72345', 'compiler source differs')
        self.namespace_before = self.namespace()
        self.source(self.head, HERE + 'check.py')
        selected_raw = self.source(SELECTION, HERE + 'selection.json')
        require(blob(selected_raw) == SELECTION_BLOB, 'external selection differs')
        self.selected = json.loads(selected_raw)
        transport_raw = self.source(TRANSPORT, HERE + 'calibration-transport.json')
        require(blob(transport_raw) == TRANSPORT_BLOB, 'calibration transport differs')
        self.transport = json.loads(transport_raw)
        require(self.transport['selection'] == dict(git=SELECTION, path=HERE + 'selection.json',
                blob=SELECTION_BLOB), 'calibration transport selection differs')
        diagnostic_raw = self.source(DIAGNOSTIC, HERE + 'calibration-diagnostic.json')
        require(blob(diagnostic_raw) == DIAGNOSTIC_BLOB, 'calibration diagnostic differs')
        freeze_record = self.selected['packet']
        raw = self.source(freeze_record['git'], freeze_record['path'])
        exact(dict(bytes=len(raw), blob=blob(raw)), freeze_record)
        self.freeze = json.loads(raw); self.packet_raw = {}
        for row in self.freeze['files']:
            raw = self.source(PACKET, HERE + row['path'])
            exact(dict(bytes=len(raw), blob=blob(raw)), row)
            self.packet_raw[row['path']] = raw
        runtime_record = self.selected['original_runtime']
        raw = self.source(runtime_record['git'], runtime_record['path'])
        exact(dict(bytes=len(raw), blob=blob(raw)), runtime_record)
        self.runtime = json.loads(raw)
        reader_raw = self.source(READER, HERE + 'reader.py')
        require(len(reader_raw) == 15295 and blob(reader_raw) == '418ea17a97b60eb91fbbffea9aa2780e47b6a65a',
                'ordinary reader differs')
        reader_module = load(self.root / HERE / 'reader.py', reader_raw, '_ordinary_controller_reader')
        self.reader = reader_module.Reader(self.root)
        self.case_root = Path(self.selected['case_root'])
        require(self.case_root == self.case_root.resolve() and self.case_root.parent == Path('/tmp')
                and not self.case_root.exists() and not self.case_root.is_symlink()
                and str(self.case_root) != self.selected['original_corpus']['old_case_root'], 'fresh new case root required')
        prediction = json.loads(self.packet_raw['FRAME-PREDICTION.json'])
        require(len(str(self.root).encode('utf-8')) == prediction['reference_vive_root_utf8_bytes'] == 21
                and self.reader.expected_request('P-short-0')['source'] == prediction['short_source']
                and self.reader.expected_request('N12-long-full-W')['source'] == prediction['long_source'],
                'N12 selected root/path prediction differs')
        old_record = self.selected['original_receiver']
        old_raw = self.source(old_record['git'], old_record['path'])
        exact(dict(bytes=len(old_raw), blob=blob(old_raw)), old_record)
        self.old_module = load(self.root / old_record['path'], old_raw, '_ordinary_controller_old_receiver')
        self.old_receiver = self.old_module.Receiver(self.root)
        recipe_record = self.selected['installation_recipe']
        recipe_raw = self.source(recipe_record['git'], recipe_record['path'])
        exact(dict(bytes=len(recipe_raw), blob=blob(recipe_raw)), recipe_record)
        self.recipe = load(self.root / recipe_record['path'], recipe_raw, '_ordinary_controller_recipe')
        self.process = load(self.root / PROCESS_PATH, self.source(PROCESS, PROCESS_PATH), '_ordinary_controller_process')
        approval_record = self.selected['source_approval']
        raw = self.source(approval_record['git'], approval_record['path'])
        exact(dict(bytes=len(raw), blob=blob(raw)), approval_record)
        self.approval = json.loads(raw)
        for row in self.approval['members']:
            raw = self.source(row['git'], row['physical'], current=False)
            exact(dict(bytes=len(raw), blob=blob(raw)), row)
        self.corpus = self.root / self.selected['original_corpus']['directory']
        require(self.corpus == self.corpus.resolve(strict=True) and self.corpus.is_dir(), 'canonical selected corpus required')
        self.corpus_before = tree_stamp(self.corpus)
        stamp, old_report_raw = inspect_file(self.corpus / 'report.json', retain=True)
        require(stamp['blob'] == self.selected['original_corpus']['report_blob'], 'original report differs')
        self.old_report = json.loads(old_report_raw)
        require(self.old_report['status'] == 'passed-sixteen-positive-workers-only'
                and self.old_report['source_revision'] == self.selected['original_corpus']['producer']
                and self.old_report['first_failure'] is None, 'original cohort not selected success')
        self.verify_installation()
        for row in (self.runtime['query']['artifact'], self.runtime['query']['build_record']):
            path = self.root / row['path']; stamp, _ = inspect_file(path)
            exact(stamp, row); self.external[path] = stamp
        require(all(self.transport['original_image'][key] == self.runtime['query']['artifact'][key]
                for key in ('path', 'bytes', 'blob')), 'calibration archived object association differs')
        interpreter = self.runtime['interpreter']
        logical, canonical_path = Path(interpreter['invocation']), Path(interpreter['canonical'])
        require(logical.resolve(strict=True) == canonical_path, 'interpreter invocation retargeted')
        stamp, _ = inspect_file(canonical_path); exact(stamp, interpreter)
        self.external[canonical_path] = stamp
        self.interpreter_link = (logical, identity(logical.lstat()))
        self.case_root.mkdir(mode=0o700)
        self.own(self.case_root / 'providers/reader.vive', self.packet_raw['fixtures/reader.vive'])
        self.own(self.case_root / 'providers/bad.vive', self.packet_raw['fixtures/bad-provider.vive'])
        self.stage_calibration_image()
        self.plan = [(mode, self.reader.worker_case(name)) for mode in (0, 1) for name in self.reader.case_ids()]
        require(len(self.plan) == 40 and len({(mode, row['id']) for mode, row in self.plan}) == 40, 'worker plan differs')
        self.report.update(status='ready', planned_calibrations=2, planned_workers=40,
            source_predicted_worker_query_attempts=36, actor_plan=[dict(kind='calibration', case=name)
                for name in ('C-good-Reader', 'C-bogus-Core65')] +
                [dict(kind='worker', mode=mode, case=row['id']) for mode, row in self.plan])
        self.guard('ready', full_external=True)

    def verify_installation(self):
        self.installed = self.corpus / 'installation'
        selected = self.selected['installation']
        raw = {}
        for name, expected in [('profile.json', selected['profile_blob']), ('bundle.json', selected['bundle_blob']),
                               ('manifest.json', selected['manifest_blob']),
                               ('approval.json', self.selected['source_approval']['blob']),
                               ('captured_loader.py', self.runtime['bootstrap']['blob'])]:
            stamp, data = inspect_file(self.installed / name, retain=True)
            require(stamp['blob'] == expected, 'restored installation object differs: ' + name)
            raw[name] = data
        profile, bundle, manifest = (json.loads(raw[name]) for name in ('profile.json', 'bundle.json', 'manifest.json'))
        self.recipe.verify_offered_profile(self.root, profile)  # External29 authority, never capture()/encoding.
        canonical_profile = json.dumps(profile, sort_keys=True, separators=(',', ':'), ensure_ascii=True).encode('ascii')
        require(blob(canonical_profile) == selected['identity'], 'installation identity differs')
        require(set(bundle) == {'schema', 'members'} and bundle['schema'] == 'vive-captured-bundle/1'
                and len(bundle['members']) == 43, 'bundle closure differs')
        total = 0
        for offered, approved in zip(bundle['members'], self.approval['members']):
            require(set(offered) == {'module', 'source_b64'} and offered['module'] == approved['module'], 'bundle row differs')
            data = base64.b64decode(offered['source_b64'], validate=True)
            exact(dict(bytes=len(data), blob=blob(data)), approved); total += len(data)
        require(total == 493257 and manifest['member_count'] == 43 and manifest['source_bytes'] == total
                and manifest['installation'] == selected['identity'], 'installation count differs')
        self.report['installation'] = manifest

    def stage_calibration_image(self):
        original, offered = self.transport['original_image'], self.transport['owned_image']
        archived = self.root / original['path']
        stamp, raw = inspect_file(archived, retain=True)
        exact(stamp, original)
        require(stamp == self.external[archived] and stat.S_IMODE(stamp['identity'][-1]) == original['mode_at_review'] == 0o644,
                'archived calibration image changed')
        target = Path(offered['path'])
        require(target == self.case_root / 'query/calibration.elf' and offered['mode'] == 0o700
                and offered['fresh'] is True, 'owned calibration transport differs')
        # The fresh descriptor receives its execute mode before any final stamp.
        self.own(target, raw, mode=0o700)
        exact(self.protected[target], offered)
        require(inspect_file(archived)[0] == stamp, 'archived calibration image changed during copy')
        self.report['calibration_transport'] = dict(git=TRANSPORT, blob=TRANSPORT_BLOB,
            original=dict(path=str(archived), **stamp), owned=dict(path=str(target), **self.protected[target]))
        self.save()

    def stage_worker(self, row, directory):
        request = self.reader.expected_request(row['id'])
        name = row.get('fixture', row.get('source_fixture'))
        raw = self.packet_raw[name]
        self.own(directory / 'inputs/source.bin', raw)
        self.own(Path(request['source']), raw, replace=True)
        for index, dependency in enumerate(row.get('additional_files', ())):
            raw = self.packet_raw[dependency['fixture']]
            self.own(directory / ('inputs/dependency-' + str(index) + '.bin'), raw)
            self.own(Path(dependency['target']), raw, replace=True)
        self.own(directory / 'request.json', request_bytes(request))
        return request

    def stage_faults(self):
        spec = json.loads(self.packet_raw['ARTIFACT-DERIVATIONS.json'])
        for name, target in [('wrong_ELF', 'query/wrong.elf'), ('wrong_owner', 'query/wrong-record.json')]:
            _, raw = inspect_file(self.root / spec[name]['base_path'], retain=True)
            changed = derive_fault(raw, spec[name])
            self.own(self.case_root / target, changed)
            self.report.setdefault('owned_fault_inputs', []).append(dict(path=str(self.case_root / target),
                bytes=len(changed), blob=blob(changed), derivation=name, executable=False))
        self.save()

    def invoke(self, actor, directory, *, timeout, full_external=False):
        index = len(self.report['actors'])
        check_actor_order(actor, index, self.report['actor_plan'], self.report['calibrations_validated'])
        require(actor['argv'][0] != str(self.case_root / 'query/wrong.elf'), 'wrong ELF may never execute')
        self.guard('before:' + str(index), full_external=full_external)
        actor.update(index=index, outcome='attempted', validated=False)
        self.report['actors'].append(actor); self.save()
        try:
            result = self.process.run_process(actor['argv'], cwd=actor['cwd'], env=actor['environment'],
                                               timeout=timeout, binary=True)
        except BaseException as error:
            for name in ('stdout', 'stderr'):
                data = getattr(error, name, b'') or b''
                require(type(data) is bytes, 'process diagnostic changed type')
                self.own(directory / (name + '.bin'), data)
            actor['outcome'] = type(error).__name__
            self.failure('process:' + str(index), error)
            try:
                self.guard('after-error:' + str(index), full_external=full_external)
            except BaseException as guard_error:
                self.failure('guard-after-error:' + str(index), guard_error)
            raise
        require(type(result.stdout) is bytes and type(result.stderr) is bytes, 'process streams are not binary')
        self.own(directory / 'stdout.bin', result.stdout); self.own(directory / 'stderr.bin', result.stderr)
        actor.update(outcome='completed', returncode=result.returncode,
                     stdout_bytes=len(result.stdout), stderr_bytes=len(result.stderr))
        key = 'calibrations_completed' if actor['kind'] == 'calibration' else 'workers_completed'
        self.report[key] += 1
        if actor['kind'] == 'worker':
            self.report['modes'][str(actor['mode'])]['completed'] += 1
        self.save(); self.guard('after:' + str(index), full_external=full_external)
        return result

    def run_calibrations(self):
        for name in ('C-good-Reader', 'C-bogus-Core65'):
            expected = self.reader.expected_calibration(name)
            directory = self.out / 'calibration' / name
            directory.mkdir(mode=0o700, parents=True)
            self.own(directory / 'input.json', request_bytes(expected))
            raw = self.packet_raw[expected['provider_fixture']]
            self.own(directory / 'provider.bin', raw)
            actor = dict(kind='calibration', case=name, argv=expected['argv'], cwd=expected['cwd'],
                         environment=expected['environment'])
            result = self.invoke(actor, directory, timeout=120, full_external=True)
            self.reader.receive_calibration(name, argv=actor['argv'], cwd=actor['cwd'], environment=actor['environment'],
                rc=result.returncode, stdout=result.stdout, stderr=result.stderr)
            actor['validated'] = True; self.report['calibrations_validated'] += 1; self.save()

    def run_workers(self):
        require(self.report['calibrations_validated'] == 2, 'calibrations must validate first')
        self.stage_faults()
        for mode, row in self.plan:
            directory = self.out / ('mode-' + str(mode)) / row['id']
            directory.mkdir(mode=0o700, parents=True)
            request = self.stage_worker(row, directory)
            argv = [self.runtime['interpreter']['invocation'], '-I', '-S', '-B', *(['-O'] if mode else []),
                str(self.installed / 'captured_loader.py'), str(self.installed / 'profile.json'),
                str(self.installed / 'bundle.json'), str(directory / 'request.json')]
            actor = dict(kind='worker', case=row['id'], mode=mode, argv=argv, cwd=str(self.root),
                         environment=copy.deepcopy(self.runtime['environment']))
            result = self.invoke(actor, directory, timeout=600)
            observation = self.reader.receive_worker(row['id'], mode, sent_request=request,
                rc=result.returncode, stdout=result.stdout, stderr=result.stderr)
            require(observation.wire == result.stdout, 'receiver discarded complete W')
            actor['validated'] = True; self.report['workers_validated'] += 1
            count = self.report['modes'][str(mode)]; count['validated'] += 1
            count['predicted_query_attempts'] += 2 if observation.success else row['expected_query_attempts_from_source']
            if observation.success:
                count['positives'] += 1; count['reported_checked_queries'] += 2
                self.report['checked_queries_reported'] += 2
            elif result.returncode == 2:
                count['budget_refusals'] += 1
            else:
                count['inner_refusals'] += 1
            self.save()

    def old_input(self, mode, case_id):
        actors = [row for row in self.old_report['actors'] if row['mode'] == mode and row['case'] == case_id]
        require(len(actors) == 1 and actors[0]['validated'] is True and actors[0]['outcome'] == 'completed'
                and type(actors[0]['returncode']) is int and actors[0]['returncode'] == 0
                and actors[0]['cwd'] == str(self.root), 'original actor association differs')
        relative = 'mode-' + str(mode) + '/' + case_id
        values = {}
        for name in ('request.json', 'stdout.bin', 'stderr.bin'):
            stamp, raw = inspect_file(self.corpus / relative / name, retain=True)
            selected = [row for row in self.old_report['files'] if row['path'].endswith('/' + relative + '/' + name)]
            require(len(selected) == 1, 'original file association ambiguous')
            exact(stamp, selected[0])
            self.own(self.out / 'old-inputs' / relative / name, raw)
            values[name] = raw
        return dict(case_id=case_id, mode=mode, request=self.old_module.strict_json(values['request.json']),
                    stdout=values['stdout.bin'], stderr=values['stderr.bin'], rc=actors[0]['returncode'])

    def old_call(self, item, label, *, offered=None, expected_reason=None):
        stdout = item['stdout'] if offered is None else offered
        self.report['saved_reader_calls'] += 1
        row = dict(label=label, mode=item['mode'], case=item['case_id'], expected_reason=expected_reason,
                   request_blob=blob(request_bytes(item['request'])), stdout_blob=blob(stdout), outcome='attempted')
        self.report['saved_controls'].append(row); self.save()
        try:
            value = self.old_receiver.receive_success(item['case_id'], item['mode'], sent_request=item['request'],
                returncode=item['rc'], stdout=stdout, stderr=item['stderr'])
        except self.old_module.ReceiverError as error:
            require(expected_reason is not None and error.reason == expected_reason,
                    'saved old wire refused for wrong cause')
            row.update(outcome='refused', reason=error.reason); self.save()
            return None
        require(expected_reason is None, 'saved corruption accepted')
        row['outcome'] = 'validated'; self.save()
        return value

    def run_saved_controls(self):
        require(self.report['workers_validated'] == 40, 'worker subset must validate before saved controls')
        spec = self.reader.old_corpus_spec()
        for mode in (0, 1):
            before = self.old_input(mode, 'before/worker/2')
            after = self.old_input(mode, 'after/worker/2')
            left = self.old_call(before, 'N05-before-positive')
            right = self.old_call(after, 'N05-after-positive')
            self.old_module.same(before['request'], after['request'], 'old pair request differs')
            self.old_module.same(left.facts(), right.facts(), 'old pair fact differs')
            require(left.source_blob != right.source_blob, 'old pair Source identity equal')
            self.own(self.out / 'saved' / ('mode-' + str(mode)) / 'N05-offered.bin', before['stdout'])
            self.old_call(after, 'N05-old-as-after', offered=before['stdout'], expected_reason='dependencies')
            shadow = self.old_input(mode, 'shadow/run/5')
            selected = spec['N13']['positive_corpus']
            require(len(shadow['stdout']) == selected['stdout_bytes'] and blob(shadow['stdout']) ==
                    selected['mode' + str(mode) + '_stdout_blob'], 'original shadow object differs')
            reply = self.old_module.strict_json(shadow['stdout'])
            count = 0
            for label, changed, reason in old_faults(spec['N13'], reply):
                self.old_call(shadow, 'N13-positive:' + label)
                offered = request_bytes(changed)  # Saved response data stays integer-only.
                self.own(self.out / 'saved' / ('mode-' + str(mode)) / 'N13' / (str(count) + '.bin'), offered)
                self.old_call(shadow, 'N13-corrupt:' + label, offered=offered, expected_reason=reason)
                count += 1
            require(count == spec['N13']['per_mode']['total'] == 156, 'saved corruption count differs')
        require(self.report['saved_reader_calls'] == 630, 'old saved reader call bound differs')

    def run(self):
        self.run_calibrations()
        self.run_workers()
        self.run_saved_controls()
        self.guard('final', full_external=True)
        require(len(self.report['actors']) == 42 and self.report['calibrations_completed'] ==
                self.report['calibrations_validated'] == 2 and self.report['workers_completed'] ==
                self.report['workers_validated'] == 40 and self.report['checked_queries_reported'] == 16
                and self.report['saved_reader_calls'] == 630, 'ordinary cohort incomplete')
        expected = dict(completed=20, validated=20, positives=4, inner_refusals=15,
                        budget_refusals=1, predicted_query_attempts=18, reported_checked_queries=8)
        require(all(count == expected for count in self.report['modes'].values()), 'mode counts differ')
        require(all(row['outcome'] == 'completed' and row['validated'] is True for row in self.report['actors']),
                'target actor not validated')
        self.report['status'] = 'passed-selected-ordinary-subset'
        self.save()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root', type=Path, required=True)
    parser.add_argument('--source-revision', required=True)
    parser.add_argument('--artifacts', type=Path, required=True)
    args = parser.parse_args()
    controller = Controller(args)
    try:
        controller.preflight()
        controller.run()
    except BaseException as error:
        controller.failure('controller', error)
        raise


if __name__ == '__main__':
    main()
