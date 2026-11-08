# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Unrun four-call owned join gate; imports targets only after Root metadata."""
import argparse
from copy import deepcopy
import hashlib
import importlib
import json
import os
from pathlib import Path
import re
import signal
import stat
import subprocess
import sys
from unittest.mock import patch

ROOT = Path('/home/shahzad/~~/vive')
HERE = 'surface/tests/context/custody-owned-join/'
OUTPUT = Path('/tmp/vive-custody-owned-join-gate-20261108-01')
CASES = Path('/tmp/vive-custody-owned-join-20261108-01')
IDS = ('J01-healthy', 'J02-unused', 'J03-provider-drift', 'J04-source-drift')
ENV = dict(PATH='/usr/sbin:/usr/bin:/bin', LC_ALL='C.UTF-8', TZ='UTC')
# Root must address an already committed known record before any launch. It has
# schema,parent_runtime,source_trees only; no future producing-HEAD/self hash.
ROOT_SELECTION = {'git': '8af2e1aa97e57f8e01a4614a6fdb8450781a6f3e', 'path': 'surface/tests/context/custody-owned-join/execution-selection.json', 'bytes': 924, 'blob': '61d0cb19bf58ee187c9698858aeee60d33b825bb'}
DATA_OBJECT = (42155, '2b56f4ff1077376f071a497ec2465202eb522827')
OLD_SELECTION = 'surface/tests/context/scope-origins/captured/parser95df/positives/execution-selection.json'


def need(value, reason):
    if not value:raise ValueError(reason)


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'), ensure_ascii=False, allow_nan=False).encode('utf-8')


def blob(raw):
    return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()


def strict(raw):
    def pairs(rows):
        value = {}
        for key, part in rows:need(key not in value, 'duplicate JSON key'); value[key] = part
        return value
    def number(_):raise ValueError('integer JSON required')
    return json.loads(raw.decode('utf-8'), object_pairs_hook=pairs, parse_float=number, parse_constant=number)


def identity(info):
    return [info.st_dev, info.st_ino, info.st_size, info.st_mtime_ns, info.st_ctime_ns, info.st_mode]


def read_file(path, known=None, retain=False):
    need(path.is_absolute() and path == path.resolve(strict=True), 'canonical regular file required')
    with os.fdopen(os.open(path, os.O_RDONLY | os.O_CLOEXEC | os.O_NONBLOCK | os.O_NOFOLLOW), 'rb') as stream:
        info = os.fstat(stream.fileno()); need(stat.S_ISREG(info.st_mode), 'regular file required')
        if known:need(info.st_size == known[0], 'selected file size differs')
        digest = hashlib.sha1(b'blob '+str(info.st_size).encode()+b'\0'); chunks = []; count = 0
        while part := stream.read(1024*1024):
            digest.update(part); count += len(part)
            if retain:chunks.append(part)
        need(identity(info) == identity(os.fstat(stream.fileno())) == identity(path.lstat()) and count == info.st_size,
             'file changed while read')
    fact = dict(bytes=count, blob=digest.hexdigest(), identity=identity(info))
    if known:need((count, fact['blob']) == tuple(known), 'selected file object differs')
    return fact, b''.join(chunks) if retain else None


def run_case(case, effects):
    """Small controller-only boundary for Root's closed fake-effect controls."""
    try:
        effects.before(case)
        caught = None; answer = None
        try:answer = effects.inspect(case)
        except BaseException as error:
            if not effects.matches_expected(case, error):raise
            caught = error
        effects.verify(case, answer, caught)
        effects.after(case)
        return True
    except BaseException as error:
        effects.fail(error)
        return False


class Effects:
    def __init__(self, revision):
        need(re.fullmatch(r'[0-9a-f]{40}', revision) is not None, 'actual full revision required')
        self.revision = revision; self.output_owned = False; self.bound = False
        self.protected = {}; self.case_files = {}; self.receipts = {}; self.report_fact = None
        self.report = dict(schema='owned-join-four-call-gate/1', status='running', source_revision=revision,
            argv=list(sys.argv), cwd=os.getcwd(), cases=[], inputs={}, guards=[], failures=[], first_failure=None,
            join_calls=0, host_snapshots=0, workers_completed=0, complete_worker_frames_admitted=0,
            planned_writes=0, returned_join_successes=0, returned_source_failures=0, expected_drift_exceptions=0,
            independent_worker_inner_count=None, query_children_predicted=14, worker_reported_observations=0,
            limits='Normal fixed-input join only; no public basis/native/cost/all-tree cleanup or hostile-memory claim.')

    def fail(self, error):
        row = dict(type=type(error).__name__, reason=str(error))
        self.report['failures'].append(row)
        if self.report['first_failure'] is None:self.report['first_failure'] = deepcopy(row)

    def keep(self, name, raw):
        path = OUTPUT/name
        with os.fdopen(os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600), 'wb') as stream:stream.write(raw)
        fact = read_file(path)[0]; self.receipts[str(path)] = deepcopy(fact)
        return dict(path=str(path), **fact)

    def save(self):
        need(self.output_owned, 'refuse report write to unowned root')
        info = OUTPUT.lstat(); need([info.st_dev, info.st_ino, info.st_mode] == self.output_identity, 'output replaced')
        report = OUTPUT/'report.json'
        if self.report_fact is not None:need(read_file(report)[0] == self.report_fact, 'report changed externally')
        temporary = OUTPUT/'.report-next.json'
        with os.fdopen(os.open(temporary, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600), 'wb') as stream:
            stream.write(json.dumps(self.report, indent=2, ensure_ascii=False, allow_nan=False).encode()+b'\n')
        if self.report_fact is None:need(not report.exists() and not report.is_symlink(), 'preexisting report')
        os.replace(temporary, report); self.report_fact = deepcopy(read_file(report)[0])

    def protect(self, path, known=None, retain=False):
        fact, raw = read_file(path, known, retain)
        self.protected[str(path)] = deepcopy(fact); self.report['inputs'][str(path)] = deepcopy(fact)
        return raw

    def git(self, *tail):
        need(read_file(Path(self.git_row['path']))[0] == self.git_fact, 'Git identity changed')
        result = subprocess.run([self.git_row['path'], '-C', str(ROOT), *tail], env=ENV, capture_output=True, timeout=30)
        need(result.returncode == 0 and result.stderr == b'', 'read-only Git query failed')
        return result.stdout

    def preflight(self):
        need(all(not p.exists() and not p.is_symlink() for p in (OUTPUT, CASES)), 'output/case root already exists')
        need(ROOT_SELECTION is not None, 'Root live selection is unbound')
        need(Path.cwd() == ROOT and sys.pycache_prefix == str(OUTPUT/'pycache') and sys.dont_write_bytecode,
             'selected fresh-prefix/no-write parent required')
        old = strict(self.protect(ROOT/OLD_SELECTION, (4661, '789f20eeea636b6e5b851d0fa2feb9869563254a'), True))
        self.old = old; self.git_row = old['git_tool']
        self.git_fact = read_file(Path(self.git_row['path']), (self.git_row['bytes'], self.git_row['blob']))[0]
        need(self.git_fact['identity'] == self.git_row['identity'], 'Git selected identity differs')
        self.protected[self.git_row['path']] = deepcopy(self.git_fact)
        # Standalone policy initialization precedes the first Git/Popen/thread.
        signal.signal(signal.SIGCHLD, signal.SIG_DFL)
        need(self.git('rev-parse', 'HEAD').decode().strip() == self.revision, 'actual HEAD differs')
        need(self.git('status', '--porcelain', '--untracked-files=all') == b'', 'clean full index/worktree required')
        live_raw = self.protect(ROOT/ROOT_SELECTION['path'], (ROOT_SELECTION['bytes'], ROOT_SELECTION['blob']), True)
        need(live_raw == self.git('show', ROOT_SELECTION['git']+':'+ROOT_SELECTION['path']), 'addressed Root selection differs')
        live = strict(live_raw)
        need(set(live) == {'schema', 'parent_runtime', 'source_trees'} and live['schema'] == 'Root-owned-join-live/1', 'closed live record required')
        observed = dict(schema='Root-owned-join-parent-probe/1', executable=sys.executable, version=sys.version,
            dont_write_bytecode=sys.dont_write_bytecode, flags={k:getattr(sys.flags, k) for k in ('ignore_environment', 'isolated', 'no_site', 'optimize')},
            parent_environment=dict(os.environ), pycache_prefix=sys.pycache_prefix, xoptions=dict(sys._xoptions),
            repository_imports=[n for n in sys.modules if n == 'surface' or n.startswith('surface.')], target_workers_queries=0)
        need(canonical(observed) == canonical(live['parent_runtime']), 'exact parent runtime differs')
        self.report['parent_runtime'] = observed
        python = old['interpreter']; need(sys.executable == python['invocation'] and str(Path(sys.executable).resolve(strict=True)) == python['canonical'], 'Python association differs')
        self.python_link = dict(identity=identity(Path(sys.executable).lstat()), target=os.readlink(sys.executable))
        need(self.python_link['identity'] == python['logical_identity'], 'logical interpreter differs')
        self.protect(Path(python['canonical']), (python['bytes'], python['blob']))
        need(self.protected[python['canonical']]['identity'] == python['identity'], 'canonical interpreter differs')
        for directory in ('surface/compiler', 'surface/tools'):
            need(self.git('rev-parse', 'HEAD:'+directory).decode().strip() == live['source_trees'][directory], 'selected parent source tree differs')
            for path in sorted((ROOT/directory).rglob('*.py')):
                relative = path.relative_to(ROOT).as_posix(); raw = self.protect(path, retain=True)
                need(raw == self.git('show', self.revision+':'+relative), 'parent source is not Git-owned')
        need(Path(__file__).resolve() == ROOT/(HERE+'check_live.py'), 'promote reviewed controller first')
        raw = self.protect(Path(__file__).resolve(), retain=True)
        need(raw == self.git('show', self.revision+':'+HERE+'check_live.py'), 'controller is not Git-owned')
        self.data = strict(self.protect(ROOT/(HERE+'DATA.json'), DATA_OBJECT, True))
        need([r['id'] for r in self.data['records']] == list(IDS), 'four fixed cases/order required')
        need(set(live['source_trees']) == {'surface/compiler', 'surface/tools'}, 'complete selected parent trees required')
        for path, row in [(INSTALLATION_PATH(old)/name, fact) for name, fact in old['installation']['files'].items()] + [(Path(r['path']), r) for r in old['query'].values()]:
            self.protect(path, (row['bytes'], row['blob']))
            need(self.protected[str(path)]['identity'] == row['identity'], 'selected tool/installation identity differs')
        self.installation_identity = identity(INSTALLATION_PATH(old).lstat())
        need(self.installation_identity == old['installation']['directory_identity'], 'installation directory differs')
        need(sorted(p.name for p in INSTALLATION_PATH(old).iterdir()) == sorted(old['installation']['files']), 'five complete installation images required')
        self.bound = True

    def load_targets(self):
        need(not any(n == 'surface' or n.startswith('surface.') for n in sys.modules), 'no parent targets before metadata')
        sys.path.insert(0, str(ROOT))
        # Root approved current parent trees; fresh -X prefix plus -B prevents
        # stale repository pyc substitution. No copied historical namespace.
        self.join = importlib.import_module('surface.tools.custody_inspection')
        self.sealed = importlib.import_module('surface.tools.sealed_query')
        self.snapshot_module = importlib.import_module('surface.tools.checked_snapshot')
        self.authored = importlib.import_module('surface.compiler.authored_sites')
        self.facts_module = importlib.import_module('surface.compiler.custody_facts')
        self.edit = importlib.import_module('surface.tools.edit')
        self.runner = importlib.import_module('surface.tools.custody_runner')
        need((len(self.runner.FIXED_LAUNCHER.encode()), blob(self.runner.FIXED_LAUNCHER.encode())) == (2832, '66bd5828055acbf9fdb9284098aacdc366db9a76'), 'selected launcher differs')

    def stage(self):
        OUTPUT.mkdir(mode=0o700); self.output_owned = True
        info = OUTPUT.lstat(); self.output_identity = [info.st_dev, info.st_ino, info.st_mode]; self.save()
        CASES.mkdir(mode=0o700); (CASES/'m0').mkdir(mode=0o700)
        for case in self.data['records']:
            root = Path(case['root']); need(root == CASES/'m0'/case['id'][4:], 'fixed case path differs')
            root.mkdir(mode=0o700)
            for name in ('sources', 'providers'):(root/name).mkdir(mode=0o700)
            for field, reference in [('source', 'initial_source'), ('provider', 'initial_provider')]:
                path = Path(case[field]); expected = root/('sources/lease_prefix.vive' if field == 'source' else 'providers/reader.vive')
                need(path == expected, 'fixed input leaf differs'); raw = self.data['inputs'][case[reference]]['utf8'].encode()
                with os.fdopen(os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600), 'wb') as stream:stream.write(raw)
                self.case_files[str(path)] = deepcopy(read_file(path)[0])
        self.case_dirs = {str(p):[p.lstat().st_dev, p.lstat().st_ino, p.lstat().st_mode] for p in [CASES, *CASES.rglob('*')] if p.is_dir()}
        self.report['initial_case_files'] = deepcopy(self.case_files)
        self.report['initial_case_directories'] = deepcopy(self.case_dirs); self.save()

    def guard(self, label):
        need(self.git('rev-parse', 'HEAD').decode().strip() == self.revision and self.git('status', '--porcelain', '--untracked-files=all') == b'', 'HEAD/index/worktree changed')
        for path, fact in self.protected.items():need(read_file(Path(path))[0] == fact, 'protected input changed: '+path)
        need(dict(identity=identity(Path(sys.executable).lstat()), target=os.readlink(sys.executable)) == self.python_link, 'Python logical link changed')
        need(identity(INSTALLATION_PATH(self.old).lstat()) == self.installation_identity, 'installation directory changed')
        need(not (OUTPUT/'pycache').exists() and not (OUTPUT/'pycache').is_symlink(), 'unexpected parent pycache')
        if hasattr(self, 'case_dirs'):
            actual = {str(p) for p in [CASES, *CASES.rglob('*')]}; need(actual == set(self.case_dirs) | set(self.case_files), 'owned case membership differs')
            for path, expected in self.case_dirs.items():
                info = Path(path).lstat(); need([info.st_dev, info.st_ino, info.st_mode] == expected and not Path(path).is_symlink(), 'owned case directory changed')
            for path, expected in self.case_files.items():need(read_file(Path(path))[0] == expected, 'owned case input changed')
        for path, expected in self.receipts.items():need(read_file(Path(path))[0] == expected, 'owned receipt changed')
        self.report['guards'].append(label)

    def before(self, case):
        self.guard('before:'+case['id']); self.active = dict(id=case['id'], host=[], objects=0, origins=0, prepares=0, workers=0, admitted=0, write_complete=False)
        self.report['cases'].append(self.active); self.report['join_calls'] += 1

    def inspect(self, case):
        self.current = case; self.error_during_effect = None
        self.expected_wire = expected_wire(self.data, case) if case['predicted_workers'] else None
        base = self.data['worker_dependency_base']; producer = {k:deepcopy(base[k]) for k in ('capture', 'limits', 'trust')}
        producer['query'] = {k:deepcopy(v) for k,v in base['query'].items() if k not in ('requested_artifact', 'requested_build_record')}
        selection = self.join.custody_selection.parse_selection(canonical(case['selection']))
        worker = self.join.WorkerSelection(str(INSTALLATION_PATH(self.old)), self.old['interpreter']['invocation'],
            case['request']['artifact'], case['request']['build_record'], 0, canonical(self.data['worker_header']), canonical(producer))
        query = self.sealed.SealedQuery.capture(case['request']['artifact'], expected_blob=producer['query']['artifact_blob'],
            expected_bytes=producer['query']['artifact_bytes'], build_record=read_file(Path(case['request']['build_record']), retain=True)[1], expected_record_blob=producer['query']['build_record_blob'])
        execute = query._execute; real_worker = self.runner.run_worker; observe = self.join.custody_dependencies.observe_objects
        prepare = self.runner.prepare_request
        def host(*args, **kwargs):
            result = execute(*args, **kwargs); stdout, stderr, rc = result
            index = len(self.active['host']); row = dict(returncode=rc,
                stdout=self.keep(case['id']+f'-host{index}-stdout.bin', stdout), stderr=self.keep(case['id']+f'-host{index}-stderr.bin', stderr))
            self.active['host'].append(row); self.report['host_snapshots'] += 1
            text_ref = case['query_calls'][index]['provider_text']; text = self.data['inputs'][text_ref]['utf8']
            expected = dict(version=1, entry=case['provider'], sources=[[case['provider'], text]], interface=self.data['host_expected_interface'])
            need(type(rc) is int and rc == 0 and stderr == b'' and canonical(strict(stdout)) == canonical(expected), 'complete host snapshot differs')
            return result
        def objects(inspection):
            self.active['objects'] += 1; need(case['id'] != 'J02-unused', 'forbidden unused-body object work')
            return observe(inspection)
        def origins(*args, **kwargs):
            self.active['origins'] += 1; raise ValueError('parent origin work forbidden')
        def preparing(*args, **kwargs):
            self.active['prepares'] += 1; need(case['id'] != 'J02-unused', 'forbidden unused-body preparation')
            return prepare(*args, **kwargs)
        def worker_call(prepared, **kwargs):
            self.active['workers'] += 1; need(case['id'] != 'J02-unused', 'forbidden unused-body worker')
            expected_kwargs = dict(interpreter=self.old['interpreter']['invocation'], cwd=str(Path(case['source']).parent), optimize=0)
            need(kwargs == expected_kwargs, 'fixed worker call options differ')
            argv = [expected_kwargs['interpreter'], '-I', '-S', '-B', '-c', self.runner.FIXED_LAUNCHER]
            self.active['argv'] = argv; self.active['cwd'] = expected_kwargs['cwd']; self.active['environment'] = deepcopy(ENV)
            request = canonical(case['request']); need(prepared.request_bytes == request, 'unframed transport request differs')
            framed = request+b'\n'; need(object_info(framed) == case['request_framing'], 'retained request+LF differs')
            self.active['request'] = self.keep(case['id']+'-request.json', framed)
            self.active['stdin'] = self.keep(case['id']+'-stdin.bin', prepared.stdin); self.save()
            try:result = real_worker(prepared, **kwargs)
            except BaseException as error:
                self.error_during_effect = error; self.fail(error)
                raw_result = getattr(error, 'result', None)
                for channel in ('stdout', 'stderr'):
                    raw = getattr(raw_result, channel, getattr(error, channel, None))
                    if type(raw) is bytes:self.active[channel] = self.keep(case['id']+'-worker-'+channel+'.bin', raw)
                self.save(); raise
            self.report['workers_completed'] += 1
            self.active['returncode'] = result.returncode; self.active['actual_argv'] = result.args
            self.active['stdout'] = self.keep(case['id']+'-worker-stdout.bin', result.stdout)
            self.active['stderr'] = self.keep(case['id']+'-worker-stderr.bin', result.stderr); self.save()
            need(type(result.args) is list and canonical(result.args) == canonical(argv) and type(result.returncode) is int and result.returncode == 0 and type(result.stdout) is bytes and len(result.stdout) <= 16384
                 and type(result.stderr) is bytes and result.stderr == b'' and result.stdout == self.expected_wire, 'complete worker frame differs')
            self.active['admitted'] += 1; self.report['complete_worker_frames_admitted'] += 1
            self.report['worker_reported_observations'] += 2
            if case['intervention'] is not None:self.append_lf(case)
            return result
        error = None; answer = None
        try:
            with patch.object(query, '_execute', side_effect=host), patch.object(self.runner, 'run_worker', side_effect=worker_call), \
                 patch.object(self.runner, 'prepare_request', side_effect=preparing), patch.object(self.join.custody_dependencies, 'observe_objects', side_effect=objects), \
                 patch.object(self.authored, 'index_scope_origins', side_effect=origins), patch.object(self.facts_module, 'collect_entry', side_effect=origins):
                answer = self.join.inspect_owned(case['source'], case['entry'], case['provider'], selection, query=query, worker_selection=worker)
        except BaseException as caught:error = caught
        finally:
            try:query.close()
            except BaseException as close_error:
                if error is None:error = close_error
                else:self.fail(error); self.fail(close_error)
        if error is not None:raise error
        return answer

    def append_lf(self, case):
        transition = case['intervention']; path = Path(transition['path'])
        expected_path = case['provider'] if case['id'] == 'J03-provider-drift' else case['source']
        need(str(path) == expected_path and case['id'] in ('J03-provider-drift', 'J04-source-drift'), 'fixed intervention path required')
        before = self.data['inputs'][transition['before']]; after = self.data['inputs'][transition['after']]
        fact, raw = read_file(path, (before['bytes'], before['blob']), True)
        need(raw == before['utf8'].encode() and fact == self.case_files[str(path)], 'owned write prerequisite changed')
        fd = os.open(path, os.O_WRONLY | os.O_APPEND | os.O_NONBLOCK | os.O_CLOEXEC | os.O_NOFOLLOW)
        try:
            info = os.fstat(fd); need(identity(info) == fact['identity'] and stat.S_IMODE(info.st_mode) == 0o600 and info.st_uid == os.geteuid() and info.st_nlink == 1, 'owned no-follow write identity/mode differs')
            need(os.write(fd, b'\n') == 1, 'short LF write')
        finally:os.close(fd)
        current, raw = read_file(path, (after['bytes'], after['blob']), True)
        need(raw == after['utf8'].encode() and current['identity'][:2] == fact['identity'][:2] and current['identity'][5] == fact['identity'][5], 'post-write bytes/identity differ')
        self.case_files[str(path)] = deepcopy(current)
        self.active['post_input'] = self.keep(case['id']+'-post-input.bin', raw)
        self.active['post_identity'] = deepcopy(current); self.save()
        self.active['write_complete'] = True; self.report['planned_writes'] += 1

    def matches_expected(self, case, error):
        if self.report['first_failure'] is not None or self.error_during_effect is not None:return False
        if not self.active['write_complete'] or self.active['admitted'] != 1 or len(self.active['host']) != 2:return False
        if case['id'] == 'J03-provider-drift':return type(error) is self.snapshot_module.SnapshotUnavailable and error.reason == 'provider-changed'
        if case['id'] == 'J04-source-drift':return type(error) is self.edit.EditError and error.code == 'E_STALE' and str(error) == 'Surface source changed during inspection'
        return False

    def verify(self, case, answer, caught):
        need(len(self.active['host']) == 2 and self.active['workers'] == case['predicted_workers'] and self.active['admitted'] == case['predicted_workers'], 'exact per-case call accounting differs')
        if caught is not None:
            need(answer is None and self.active['write_complete'], 'missing complete drift evidence')
            self.active['expected_exception'] = dict(type=type(caught).__name__, reason=str(caught)); self.report['expected_drift_exceptions'] += 1
        else:
            need(canonical({k:answer.legacyreply[k] for k in case['expected']['legacy_fields']}) == canonical(case['expected']['legacy_fields']), 'ordinary legacy fields differ')
            self.active['legacyreply'] = self.keep(case['id']+'-legacyreply.json', canonical(answer.legacyreply)+b'\n')
            if case['id'] == 'J02-unused':
                need(all(getattr(answer, key) is None for key in ('facts', 'request', 'worker_result', 'dependencies'))
                     and self.active['objects'] == self.active['origins'] == self.active['prepares'] == 0
                     and all(k not in answer.legacyreply for k in case['expected']['legacy_absent']), 'forbidden unused-body work/facts')
                self.report['returned_source_failures'] += 1
            else:
                need(canonical(answer.facts) == canonical(self.data['exact_facts']) and canonical(answer.request) == canonical(case['request']), 'complete joined facts/request differ')
                need(canonical(answer.dependencies.value) == canonical(strict(self.expected_wire)['result']['dependencies']), 'complete returned dependencies differ')
                self.active['facts'] = self.keep(case['id']+'-facts.json', canonical(answer.facts)+b'\n'); self.report['returned_join_successes'] += 1

    def after(self, case):
        self.guard('after:'+case['id']); self.save()


def INSTALLATION_PATH(old):
    return Path(old['installation']['directory'])


def object_info(raw):
    return dict(bytes=len(raw), blob=blob(raw), sha256=hashlib.sha256(raw).hexdigest())


def expected_wire(data, case):
    deps = deepcopy(data['worker_dependency_base']); deps.update(deepcopy(case['worker_dependency_values']))
    result = deepcopy(data['worker_result_base']); result.update(facts=deepcopy(data['exact_facts']), dependencies=deps)
    raw = canonical({**deepcopy(data['worker_header']), 'result':result})+b'\n'
    need(object_info(raw) == case['worker_stdout_framing'] and len(raw) <= 16384, 'independent complete W assembly differs')
    return raw


def main():
    parser = argparse.ArgumentParser(description=__doc__); parser.add_argument('--source-revision', required=True)
    args = parser.parse_args(); effects = None
    try:
        effects = Effects(args.source_revision); effects.preflight(); effects.load_targets(); effects.stage()
        for case in effects.data['records']:
            if not run_case(case, effects) or effects.report['first_failure'] is not None:break
        if effects.report['first_failure'] is None:
            totals = dict(join_calls=4, host_snapshots=8, workers_completed=3, complete_worker_frames_admitted=3,
                planned_writes=2, returned_join_successes=1, returned_source_failures=1, expected_drift_exceptions=2,
                worker_reported_observations=6)
            need({k:effects.report[k] for k in totals} == totals, 'complete four-case accounting differs')
        effects.guard('final')
    except BaseException as error:
        if effects is not None:effects.fail(error)
        else:print(json.dumps(dict(first_failure=dict(type=type(error).__name__, reason=str(error)))), file=sys.stderr)
    finally:
        if effects is not None:
            if effects.bound:
                try:effects.guard('finally')
                except BaseException as error:effects.fail(error)
            effects.report['status'] = 'passed-owned-join-gate' if effects.report['first_failure'] is None else 'failed-owned-join-gate'
            effects.report['final_case_files'] = deepcopy(effects.case_files)
            if effects.output_owned:
                try:effects.save()
                except BaseException as error:
                    effects.fail(error); effects.report['status'] = 'failed-owned-join-gate'
                    print(json.dumps(effects.report['first_failure']), file=sys.stderr)
            else:print(json.dumps(effects.report['first_failure']), file=sys.stderr)
    return 0 if effects is not None and effects.report['first_failure'] is None else 1


if __name__ == '__main__':
    raise SystemExit(main())
