# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Unrun two-worker stdin-launcher gate; Root alone selects and launches it."""
import argparse
from copy import deepcopy
import hashlib
import builtins
import json
import os
from pathlib import Path
import re
import signal
import stat
import subprocess
import sys
import types

sys.dont_write_bytecode = True
ROOT = Path('/home/shahzad/~~/vive')
RELATIVE = 'surface/tests/context/scope-origins/captured/parser95df/positives/'
CONTROLLER = 'surface/tests/context/custody-runner/check_live.py'
OUTPUT = Path('/tmp/vive-custody-runner-live-20261108-01')
CASE = Path('/tmp/vive-parser95df-positive-20261108-01')
INSTALLATION = Path('/tmp/vive-parser95df-encoding-20261108-01/installation')
ENV = dict(PATH='/usr/sbin:/usr/bin:/bin', LC_ALL='C.UTF-8', TZ='UTC')
SELECTION = (4661, '789f20eeea636b6e5b851d0fa2feb9869563254a')
MODULES = (
    ('source_file', 777, '543ee5a35ea05935debfaf9112b50777dd97b509'),
    ('custody_selection', 4362, '83c77d837ce54b9f2357e13fb560ad864b6975d3'),
    ('linux_processes', 4686, 'ac4b2db41d7bb290bc9c78144357560458f64e59'),
    ('custody_runner', 10309, '8e93e2490b01ccb11307f210f1facc58b5666a2b'))


def need(value, reason):
    if not value:
        raise ValueError(reason)


def blob(raw):
    return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'), ensure_ascii=False,
                      allow_nan=False).encode('utf-8')


def strict(raw):
    def pairs(rows):
        result = {}
        for key, value in rows:
            need(key not in result, 'duplicate JSON key'); result[key] = value
        return result
    def refuse(_):
        raise ValueError('integer JSON required')
    return json.loads(raw.decode('utf-8'), object_pairs_hook=pairs,
                      parse_float=refuse, parse_constant=refuse)


def identity(info):
    return [info.st_dev, info.st_ino, info.st_size, info.st_mtime_ns, info.st_ctime_ns, info.st_mode]


def read_file(path, known=None, retain=False):
    need(path.is_absolute() and path == path.resolve(strict=True), 'canonical selected file required')
    fd = os.open(path, os.O_RDONLY | os.O_NONBLOCK | os.O_CLOEXEC | os.O_NOFOLLOW)
    with os.fdopen(fd, 'rb') as stream:
        before = os.fstat(stream.fileno()); need(stat.S_ISREG(before.st_mode), 'regular selected file required')
        if known is not None:need(before.st_size == known[0], 'selected file size differs before streaming')
        digest = hashlib.sha1(b'blob '+str(before.st_size).encode()+b'\0'); chunks = []; count = 0
        while part := stream.read(1024*1024):
            digest.update(part); count += len(part)
            if retain:chunks.append(part)
        need(identity(before) == identity(os.fstat(stream.fileno())) == identity(path.lstat())
             and count == before.st_size, 'selected file changed during read')
    fact = dict(bytes=count, blob=digest.hexdigest(), identity=identity(before))
    if known is not None:
        need((count, fact['blob']) == tuple(known), 'selected bytes differ: '+str(path))
    return fact, b''.join(chunks) if retain else None


def runtime():
    flags = {name:getattr(sys.flags, name) for name in dir(sys.flags)
             if not name.startswith('_') and type(getattr(sys.flags, name)) in (int, bool)}
    return dict(implementation=sys.implementation.name, version=list(sys.version_info[:3]),
        isolated=sys.flags.isolated, no_site=sys.flags.no_site, dont_write_bytecode=sys.flags.dont_write_bytecode,
        optimize=sys.flags.optimize, flags=flags, xoptions=dict(sys._xoptions), import_paths=list(sys.path),
        warnoptions=list(sys.warnoptions), filesystem_encoding=sys.getfilesystemencoding())


def links(path):
    result = []; seen = set()
    while path.is_symlink():
        need(str(path) not in seen, 'cyclic interpreter link'); seen.add(str(path))
        target = os.readlink(path); result.append(dict(path=str(path), target=target, identity=identity(path.lstat())))
        path = Path(os.path.abspath(path.parent/target)) if not Path(target).is_absolute() else Path(target)
    return result


def case_state():
    result = {}
    for path in [CASE, *sorted(CASE.rglob('*'))]:
        info = path.lstat(); need(not path.is_symlink() and info.st_uid == os.geteuid(), 'original case owner/alias differs')
        if stat.S_ISDIR(info.st_mode):
            need(stat.S_IMODE(info.st_mode) == 0o700, 'original case directory mode')
            result[str(path)] = dict(kind='directory', identity=identity(info), names=sorted(p.name for p in path.iterdir()))
        else:
            need(stat.S_ISREG(info.st_mode) and stat.S_IMODE(info.st_mode) == 0o600 and info.st_nlink == 1,
                 'original case regular file/mode differs')
            result[str(path)] = dict(kind='file', **read_file(path)[0])
    return result


class Controller:
    def __init__(self, revision, output):
        need(re.fullmatch(r'[0-9a-f]{40}', revision) is not None, 'actual full producing revision required')
        need(output == OUTPUT, 'fixed fresh /tmp output required')
        self.revision = revision; self.output = output; self.output_owned = False; self.bound = False
        self.protected = {}; self.owned = {}; self.report_fact = None
        self.report = dict(schema='custody-stdin-two-workers/1', status='running', source_revision=revision,
            caller_argv=list(sys.argv), caller_cwd=os.getcwd(),
            actors=[], planned=[], guards=[], inputs={}, git_calls=[], failures=[], first_failure=None,
            planned_workers=2, workers_completed=0, workers_validated=0, runner_calls=0,
            source_checks_predicted=2, snapshot_invocations_predicted=4, child_attempts_predicted=4,
            worker_reported_queries=0, independent_inner_process_count=None,
            cleanup_scope='Qualified helper success path and owned worker group only; nested-query cancellation UNQUALIFIED.',
            limits='Finite stdin-launcher/Source bridge only; no hostile-stream memory ceiling, all-tree cleanup, public custody, native or cost result.')

    def own(self, relative, raw):
        path = self.output/relative
        with os.fdopen(os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600), 'wb') as stream:
            stream.write(raw)
        fact = read_file(path)[0]; self.owned[str(path)] = deepcopy(fact)
        return dict(path=str(path), **fact)

    def save(self):
        need(self.output_owned, 'refuse report write to unowned output')
        info = self.output.lstat()
        need([info.st_dev, info.st_ino, info.st_mode] == self.output_identity, 'owned output replaced')
        report = self.output/'report.json'
        if self.report_fact is not None:
            need(read_file(report)[0] == self.report_fact, 'owned report changed externally')
        temporary = self.output/'.report-next.json'
        with os.fdopen(os.open(temporary, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600), 'wb') as stream:
            stream.write(json.dumps(self.report, indent=2, ensure_ascii=False, allow_nan=False).encode()+b'\n')
        if self.report_fact is None:need(not report.exists() and not report.is_symlink(), 'preexisting report')
        os.replace(temporary, report); self.report_fact = deepcopy(read_file(report)[0])

    def prepare_output(self):
        need(not self.output.exists() and not self.output.is_symlink(), 'output already exists')
        self.output.mkdir(mode=0o700); self.output_owned = True
        info = self.output.lstat(); self.output_identity = [info.st_dev, info.st_ino, info.st_mode]
        need(stat.S_IMODE(info.st_mode) == 0o700, 'owned output mode')
        self.save()  # Save the initial report before any further initialization.

    def failure(self, error):
        row = dict(type=type(error).__name__, reason=str(error))
        self.report['failures'].append(row)
        if self.report['first_failure'] is None:self.report['first_failure'] = deepcopy(row)

    def protect(self, path, known=None, retain=False):
        fact, raw = read_file(path, known, retain)
        self.protected[str(path)] = deepcopy(fact)
        self.report['inputs'][str(path)] = deepcopy(fact)
        return raw

    def git(self, *tail):
        need(read_file(Path(self.git_selected['path']))[0] == self.git_fact, 'Git tool changed')
        argv = [self.git_selected['path'], '-C', str(ROOT), *tail]
        result = subprocess.run(argv, capture_output=True, timeout=30, env=ENV)
        self.report['git_calls'].append(dict(argv=argv, returncode=result.returncode,
            stdout_bytes=len(result.stdout), stdout_blob=blob(result.stdout), stderr_bytes=len(result.stderr), stderr_blob=blob(result.stderr)))
        need(result.returncode == 0 and result.stderr == b'', 'read-only Git query failed')
        return result.stdout

    def bind(self):
        selected_raw = self.protect(ROOT/(RELATIVE+'execution-selection.json'), SELECTION, True)
        selected = strict(selected_raw)
        need(selected['schema'] == 'Root-parser95df-positive-execution/1', 'selected input record schema')
        self.git_selected = selected['git_tool']
        self.git_fact = read_file(Path(self.git_selected['path']), (self.git_selected['bytes'], self.git_selected['blob']))[0]
        need(self.git_fact['identity'] == self.git_selected['identity'], 'selected Git identity differs')
        self.protected[self.git_selected['path']] = deepcopy(self.git_fact)
        self.report['inputs'][self.git_selected['path']] = deepcopy(self.git_fact)
        need(self.git('rev-parse', 'HEAD').decode().strip() == self.revision, 'actual HEAD differs')
        need(self.git('status', '--porcelain', '--untracked-files=all') == b'', 'clean full index/worktree required')
        need(Path(__file__).resolve() == ROOT/CONTROLLER, 'Root must promote reviewed controller before launch')
        controller_raw = self.protect(ROOT/CONTROLLER, retain=True)
        need(controller_raw == self.git('show', self.revision+':'+CONTROLLER), 'controller not owned by producing Git')
        self.buffers = []
        for name, size, digest in MODULES:
            path = ROOT/'surface/tools'/f'{name}.py'; raw = self.protect(path, (size, digest), True)
            need(raw == self.git('show', self.revision+':surface/tools/'+name+'.py'), 'parent module not Git-owned')
            self.buffers.append((name, path, raw))
        process_path = 'surface/tests/cross_layer/process-smoke/approval.json'
        process_raw = self.protect(ROOT/process_path, (2076, 'f3b1d26cf8ffc257fed68ca4a40b4d8d8edf37c7'), True)
        need(process_raw == self.git('show', '9f0965290b976fcf078c164bea7a1db35812a1ff:'+process_path), 'fixed process OS approval differs')
        manual = ROOT/RELATIVE
        manifest_raw = self.protect(manual/'MANIFEST.json', (1133, 'dd831c35f40f615dda45b4826a40c45ad7c44016'), True)
        data = {}
        for row in strict(manifest_raw)['files']:
            raw = self.protect(manual/row['path'], (row['bytes'], row['blob']), True)
            need(raw == self.git('show', '6c07d8ae2befb3b9751acb82978f27c30764f22d:'+RELATIVE+row['path']), 'manual payload not frozen Git object')
            data[row['path']] = strict(raw)
        need(len(data) == 7, 'complete seven manual payloads')
        python = selected['interpreter']; self.python = python['invocation']
        need(sys.executable == self.python and str(Path(self.python).resolve(strict=True)) == python['canonical'], 'actual caller Python association')
        need(identity(Path(self.python).lstat()) == python['logical_identity'], 'logical Python link differs')
        self.python_links = links(Path(self.python))
        self.protect(Path(python['canonical']), (python['bytes'], python['blob']))
        need(self.protected[python['canonical']]['identity'] == python['identity'], 'canonical Python identity differs')
        need(canonical(runtime()) == canonical(data['HEADERS.json']['by_mode']['0']['runtime']), 'caller runtime differs')
        self.report['caller_runtime'] = runtime()
        self.report['interpreter'] = dict(invocation=self.python, canonical=python['canonical'], links=deepcopy(self.python_links))
        need(selected['installation']['directory'] == str(INSTALLATION), 'fixed installation directory')
        need(identity(INSTALLATION.lstat()) == selected['installation']['directory_identity'], 'installation directory differs')
        self.installation_identity = identity(INSTALLATION.lstat())
        need(sorted(p.name for p in INSTALLATION.iterdir()) == sorted(selected['installation']['files']), 'complete five installation images')
        for name, row in selected['installation']['files'].items():
            self.protect(INSTALLATION/name, (row['bytes'], row['blob']))
            need(self.protected[str(INSTALLATION/name)]['identity'] == row['identity'], 'installed image identity differs')
        for key in ('artifact', 'owner'):
            row = selected['query'][key]; self.protect(Path(row['path']), (row['bytes'], row['blob']))
            need(self.protected[row['path']]['identity'] == row['identity'], 'query/owner identity differs')
        all_rows = data['ACTORS.json']['actors']; self.rows = [row for row in all_rows if row['id'] in ('P01/m0', 'P01/m1')]
        need([r['id'] for r in self.rows] == ['P01/m0', 'P01/m1'] and [r['mode'] for r in self.rows] == [0, 1], 'two fixed actors/order')
        facts = {r['id']:r['expected_facts'] for r in data['ORIGINAL-POSITIVES.json']['records']}
        self.expected = []; self.specs = []
        for index, row in enumerate(self.rows):
            deps = deepcopy(data['DEPENDENCY-BASE.json']['base']); deps.update(deepcopy(row['dependency_values']))
            result = deepcopy(data['DEPENDENCY-BASE.json']['result_base']); result.update(facts=deepcopy(facts[row['manual_id']]), dependencies=deps)
            value = deepcopy(data['HEADERS.json']['by_mode'][str(row['mode'])]); value['result'] = result
            raw = canonical(value)+b'\n'; expected = row['expected_reply_framing']
            need((len(raw), blob(raw), hashlib.sha256(raw).hexdigest()) == (9208, expected['blob'], expected['sha256']), 'independent complete W differs')
            self.expected.append(raw)
            self.specs.append(dict(index=index, id=row['id'], mode=row['mode'], request=deepcopy(row['request']),
                original_request_path=row['request_path'], cwd=str(ROOT), environment=deepcopy(ENV), timeout=600))
        sources = {r['id']:r['source_utf8'].encode('utf-8') for r in data['ORIGINAL-POSITIVES.json']['sources']}
        requests = {r['id']:canonical(r['request'])+b'\n' for r in all_rows}
        expected_paths = {str(CASE)}
        for row in data['INPUTS.json']['regular_files']:
            path = Path(row['path'])
            raw = sources[row['text_reference']['source_id']] if row['kind'] == 'Source' else (
                data['INPUTS.json']['provider_utf8'].encode('utf-8') if row['kind'] == 'Core-provider' else requests[row['actor_reference']])
            need((len(raw), blob(raw)) == (row['bytes'], row['blob']), 'manual case input differs')
            need(self.protect(path, (row['bytes'], row['blob']), True) == raw, 'original case byte mismatch')
            expected_paths.add(str(path)); expected_paths.update(str(parent) for parent in path.parents if parent == CASE or CASE in parent.parents)
        self.original_state = case_state()
        need(len(expected_paths) == 23 and set(self.original_state) == expected_paths, 'whole original23-node case membership')
        self.report['initial_case_state'] = deepcopy(self.original_state)
        self.bound = True; self.guard('initial')

    def load_runner(self):
        need(not any(name == 'surface' or name.startswith('surface.') for name in sys.modules), 'parent Surface namespace already used')
        allowed = {'surface', 'surface.tools', *('surface.tools.'+row[0] for row in MODULES)}
        original_import = builtins.__import__
        def guarded_import(name, globals=None, locals=None, fromlist=(), level=0):
            if level:
                package = globals['__package__'].split('.'); absolute = '.'.join(package[:len(package)-level+1]+([name] if name else []))
            else:absolute = name
            if absolute == 'surface' or absolute.startswith('surface.'):
                need(absolute in allowed and all(part == '*' or absolute+'.'+part in allowed or hasattr(sys.modules.get(absolute), part) for part in fromlist), 'unselected parent Surface import')
            need(not (absolute == 'compiler' or absolute.startswith('compiler.')), 'parent compiler fallback forbidden')
            return original_import(name, globals, locals, fromlist, level)
        builtins.__import__ = guarded_import
        for name in ('surface', 'surface.tools'):
            module = types.ModuleType(name); module.__path__ = []; sys.modules[name] = module
            if name == 'surface.tools':sys.modules['surface'].tools = module
        for name, path, raw in self.buffers:
            module = types.ModuleType('surface.tools.'+name); module.__file__ = str(path); module.__package__ = 'surface.tools'
            sys.modules[module.__name__] = module; setattr(sys.modules['surface.tools'], name, module)
            exec(compile(raw, str(path), 'exec', dont_inherit=True), module.__dict__)
        self.runner = sys.modules['surface.tools.custody_runner']
        launcher = self.runner.FIXED_LAUNCHER.encode('utf-8')
        need((len(launcher), blob(launcher)) == (2832, '66bd5828055acbf9fdb9284098aacdc366db9a76'), 'fixed launcher source differs')
        for spec in self.specs:
            spec['argv'] = [self.python, '-I', '-S', '-B', *(['-O'] if spec['mode'] else []), '-c', self.runner.FIXED_LAUNCHER]
        self.spec_bytes = canonical(self.specs); self.report['planned'] = deepcopy(self.specs)

    def guard(self, label):
        need(self.git('rev-parse', 'HEAD').decode().strip() == self.revision, 'HEAD changed')
        need(self.git('status', '--porcelain', '--untracked-files=all') == b'', 'index/worktree changed')
        for path, expected in self.protected.items():need(read_file(Path(path))[0] == expected, 'protected input changed: '+path)
        need(links(Path(self.python)) == self.python_links and case_state() == self.original_state, 'Python link/original cases changed')
        need(identity(INSTALLATION.lstat()) == self.installation_identity, 'installation directory changed')
        if hasattr(self, 'spec_bytes'):need(canonical(self.specs) == self.spec_bytes and canonical(self.report['planned']) == self.spec_bytes, 'fixed actor plan changed')
        for path, expected in self.owned.items():need(read_file(Path(path))[0] == expected, 'owned stream changed')
        self.report['guards'].append(label)

    def run(self):
        self.bind(); self.load_runner()
        for index, (row, expected) in enumerate(zip(self.rows, self.expected)):
            recorded_error = None
            try:
                self.guard('before:'+row['id'])
                prepared = self.runner.prepare_request(INSTALLATION, deepcopy(row['request']))
                need(prepared.request_bytes == canonical(row['request']), 'prepared request association differs')
                actor = deepcopy(self.specs[index]); self.report['actors'].append(actor)
                actor['request_file'] = self.own(f'{index:02}-request.json', prepared.request_bytes+b'\n')
                actor['stdin'] = self.own(f'{index:02}-stdin.bin', prepared.stdin)
                actor['prepared_inputs'] = [dict(path=r.path, bytes=r.bytes, blob=r.blob, identity=list(r.identity)) for r in prepared.inputs]
                self.save(); self.report['runner_calls'] += 1
                try:
                    result = self.runner.run_worker(prepared, interpreter=self.python, cwd=str(ROOT), optimize=row['mode'])
                except BaseException as error:
                    self.failure(error); recorded_error = error  # Preserve cause before receipt IO can fail.
                    actor['exception'] = dict(type=type(error).__name__, reason=str(error))
                    result = getattr(error, 'result', None)
                    if result is not None:actor['actual_argv'] = result.args
                    elif hasattr(error, 'cmd'):actor['attempted_argv'] = error.cmd
                    for channel in ('stdout', 'stderr'):
                        raw = getattr(result, channel, getattr(error, channel, None))
                        if type(raw) is bytes:actor[channel] = self.own(f'{index:02}-{channel}.bin', raw)
                    if result is not None:actor['returncode'] = result.returncode; self.report['workers_completed'] += 1
                    self.save(); raise
                actor['returncode'] = result.returncode; self.report['workers_completed'] += 1
                actor['actual_argv'] = result.args
                actor['stdout'] = self.own(f'{index:02}-stdout.bin', result.stdout)
                actor['stderr'] = self.own(f'{index:02}-stderr.bin', result.stderr)
                self.save()  # Complete raw stdin and streams precede reply admission.
                need(type(result.args) is list and canonical(result.args) == canonical(self.specs[index]['argv']), 'actual worker argv differs')
                need(type(result.returncode) is int and result.returncode == 0 and type(result.stderr) is bytes and result.stderr == b'', 'worker process result differs')
                need(type(result.stdout) is bytes and len(result.stdout) <= 16384 and result.stdout == expected, 'complete canonical manual W differs')
                reported = strict(result.stdout)['result']['dependencies']['query']['checked_queries']
                need(type(reported) is int and reported == 2, 'reported query observation differs')
                actor['validated'] = True; self.report['workers_validated'] += 1; self.report['worker_reported_queries'] += reported
            except BaseException as error:
                if error is not recorded_error:self.failure(error)
            try:self.guard('after:'+row['id'])
            except BaseException as error:self.failure(error)
            self.save()
            if self.report['first_failure'] is not None:break
        self.guard('final'); self.report['final_case_state'] = case_state()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source-revision', required=True)
    parser.add_argument('--artifacts', type=Path, required=True)
    args = parser.parse_args(); controller = None
    try:
        need(sys.platform == 'linux', 'selected Linux required')
        need(Path.cwd() == ROOT, 'fixed parent cwd required')
        # Standalone initialization before the first Git/Popen/IO-thread use.
        signal.signal(signal.SIGCHLD, signal.SIG_DFL)
        controller = Controller(args.source_revision, args.artifacts)
        controller.prepare_output(); controller.run()
    except BaseException as error:
        if controller is not None:controller.failure(error)
        else:print(json.dumps(dict(first_failure=dict(type=type(error).__name__, reason=str(error)))), file=sys.stderr)
    finally:
        if controller is not None:
            if controller.bound:
                try:controller.guard('finally')
                except BaseException as error:controller.failure(error)
            success = controller.report['first_failure'] is None and controller.report['workers_validated'] == 2
            controller.report['status'] = 'passed-two-stdin-workers' if success else 'failed-two-stdin-workers'
            if controller.output_owned:
                try:controller.save()
                except BaseException as error:
                    controller.failure(error); controller.report['status'] = 'failed-two-stdin-workers'
                    print(json.dumps(controller.report['first_failure']), file=sys.stderr)
            else:print(json.dumps(controller.report['first_failure']), file=sys.stderr)
    return 0 if controller is not None and controller.report['first_failure'] is None else 1


if __name__ == '__main__':
    raise SystemExit(main())
