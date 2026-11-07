#!/usr/bin/env python3
"""Draft positive-only captured-origin controller; not yet approved to execute.

Freeze this source and the independent receiver before targets. The thirteen
causal fault groups remain a separate qualification, even if all positives pass.
"""
import argparse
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
PACKET = 'ae2c10212e54e4776c8a595ba3ccc82ef36dd20d'
RUNTIME = '91018afd83d47c70610454e6e961c6d5bd267aed'
RUNTIME_BLOB = 'e075bb250e9d4d690d1dba2461a3d4c7704c2039'
RECIPE = 'cac427124d108c63186d4c3981f0f89092243b56'
PROCESS = 'ce8f679340fcfc4578ff39afe102248c9376bd9c'
PROCESS_PATH = 'surface/tests/cross_layer/processes.py'


def require(value, message):
    if not value:
        raise ValueError(message)


def blob(raw):
    return hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()


def identity(path):
    s = path.stat()
    return [s.st_dev, s.st_ino, s.st_size, s.st_mtime_ns, s.st_ctime_ns, s.st_mode]


def link_identity(path):
    s = path.lstat()
    return [s.st_dev, s.st_ino, s.st_size, s.st_mtime_ns, s.st_ctime_ns, s.st_mode]


def read(path):
    require(path.is_absolute() and path == path.resolve() and not path.is_symlink(),
            'redirected input: ' + str(path))
    before = identity(path)
    require(stat.S_ISREG(before[-1]), 'nonregular input: ' + str(path))
    raw = path.read_bytes()
    require(identity(path) == before and len(raw) == before[2], 'input changed while reading')
    return raw


def exact(raw, record):
    require(type(record['bytes']) is int and len(raw) == record['bytes']
            and blob(raw) == record['blob'], 'selected input bytes differ')


def load(path, raw, name):
    require(name not in sys.modules, 'reused controller module')
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    exec(compile(raw, str(path), 'exec', dont_inherit=True), module.__dict__)
    return module


class Controller:
    def __init__(self, args):
        self.root = args.root.resolve(strict=True)
        require(self.root == args.root and (self.root / 'surface/AGENTS.md').is_file(),
                'canonical Vive root required')
        self.head = args.source_revision
        require(len(self.head) == 40 and all(c in '0123456789abcdef' for c in self.head),
                'full producing revision required')
        self.out = args.artifacts.absolute()
        require(self.out == self.out.resolve() and self.out.is_relative_to(self.root / '.local/object-model-research')
                and not self.out.exists() and not self.out.is_symlink(), 'fresh owned artifacts required')
        self.out.mkdir(mode=0o700)
        self.protected = {}
        self.external = {}
        self.report = dict(schema='vive-scoped-origin-positive-controller/1', status='preparing',
            source_revision=self.head, actors=[], inputs=[], files=[], guards=[], failures=[],
            first_failure=None, workers_completed=0, workers_validated=0,
            checked_queries_reported=0, association_refusals=[],
            limits='Sixteen one-shot positive workers only. Query count is worker-reported, not an independent inner process observer. No causal fault-group, editor, native, model-cost or public-basis qualification.')
        self.save()

    def save(self):
        pending = self.out / 'report.tmp'
        pending.write_text(json.dumps(self.report, indent=2, ensure_ascii=False, allow_nan=False) + '\n')
        pending.replace(self.out / 'report.json')

    def git(self, *args):
        done = subprocess.run(['git', *args], cwd=self.root, capture_output=True, timeout=60)
        require(done.returncode == 0 and not done.stderr, 'read-only Git failed')
        return done.stdout

    def source(self, revision, relative, *, current=True):
        raw = self.git('show', revision + ':' + relative)
        if current:
            path = self.root / relative
            require(read(path) == raw, 'selected controller source changed: ' + relative)
            self.protected[path] = raw
        self.report['inputs'].append(dict(git=revision, path=relative, bytes=len(raw), blob=blob(raw)))
        return raw

    def own(self, path, raw):
        require(path == path.resolve() and not path.exists() and not path.is_symlink(), 'preexisting owned input')
        path.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
        with path.open('xb') as stream:
            stream.write(raw)
        self.protected[path] = raw
        self.report['files'].append(dict(path=str(path), bytes=len(raw), blob=blob(raw)))

    def guard(self, label, *, full_external=False):
        require(self.git('rev-parse', 'HEAD').decode().strip() == self.head, 'producing HEAD changed')
        require(self.git('diff', '--no-ext-diff', '--exit-code', 'HEAD', '--') == b'', 'tracked source changed')
        require(self.git('ls-files', '--others', '--exclude-standard') == b'', 'unexpected untracked source')
        for path, raw in self.protected.items():
            require(read(path) == raw, 'owned/selected input changed: ' + str(path))
        for path, (record, ident) in self.external.items():
            require(identity(path) == ident and path == path.resolve() and not path.is_symlink(), 'external input changed')
            if full_external:
                exact(read(path), record)
        if hasattr(self, 'interpreter_link'):
            logical, previous = self.interpreter_link
            require(link_identity(logical) == previous
                    and str(logical.resolve(strict=True)) == self.runtime['interpreter']['canonical'],
                    'interpreter invocation link changed')
        self.report['guards'].append(dict(label=label, full_external=full_external))
        self.save()

    def preflight(self):
        self.guard('initial')
        require(self.git('rev-parse', self.head + ':surface/compiler').decode().strip()
                == '2952ec757b32dd4400be848c45574ddafba72345', 'Source compiler differs from reviewed capture')
        require(Path(__file__).resolve() == self.root / PUBLIC / 'check.py', 'promote controller before execution')
        self.source(self.head, PUBLIC + 'check.py')
        receiver_raw = self.source(self.head, PUBLIC + 'receiver.py')
        runtime_raw = self.source(RUNTIME, PUBLIC + 'runtime-selection.json')
        require(blob(runtime_raw) == RUNTIME_BLOB, 'wrong fixed external runtime selection')
        self.runtime = json.loads(runtime_raw)
        record = self.runtime['source_approval']
        raw = self.source(record['git'], record['path'])
        exact(raw, record)
        self.approval = json.loads(raw)
        for row in self.approval['members']:
            raw = self.source(row['git'], row['physical'], current=False)
            exact(raw, row)
        self.packet = json.loads(self.source(PACKET, PUBLIC + 'FACTS.json'))
        self.provider = json.loads(self.source(PACKET, PUBLIC + 'PROVIDER.json'))
        for name in ('CONTRACT.md', 'ENVELOPE.json', 'PACKET.json', 'QUERY.json'):
            self.source(PACKET, PUBLIC + name)
        recipe_raw = self.source(RECIPE, PUBLIC + 'installation.py')
        exact(recipe_raw, self.runtime['installation_recipe'])
        helper_raw = self.source(PROCESS, PROCESS_PATH)
        self.receiver = load(self.root / PUBLIC / 'receiver.py', receiver_raw, '_origin_positive_receiver').Receiver(self.root)
        self.process = load(self.root / PROCESS_PATH, helper_raw, '_origin_positive_process')
        self.recipe = load(self.root / PUBLIC / 'installation.py', recipe_raw, '_origin_positive_installation')
        case_root = Path(self.runtime['case_root'])
        require(case_root == case_root.resolve() and not case_root.exists()
                and not case_root.is_symlink() and case_root.parent == Path('/tmp'), 'fresh selected case root required')
        for record in (self.runtime['query']['artifact'], self.runtime['query']['build_record']):
            path = self.root / record['path']
            exact(read(path), record)
            self.external[path] = (record, identity(path))
        interpreter = self.runtime['interpreter']
        logical = Path(interpreter['invocation'])
        path = Path(interpreter['canonical'])
        require(logical.resolve(strict=True) == path, 'selected interpreter retargeted')
        exact(read(path), interpreter)
        self.external[path] = (interpreter, identity(path))
        self.interpreter_link = (logical, link_identity(logical))
        self.guard('before-capture', full_external=True)
        self.installed, metadata = self.recipe.capture(self.root, self.out)
        for path in sorted(self.installed.iterdir()):
            self.protected[path] = read(path)
        require(metadata['installation'] == self.receiver.expected_reply(self.packet['records'][0]['id'], 0)['installation'],
                'captured installation differs from independent receiver')
        self.report['installation'] = metadata
        case_root.mkdir(mode=0o700)
        self.case_root = case_root
        row = self.provider['source']
        provider_raw = self.source(row['git'], row['path'], current=False)
        exact(provider_raw, row)
        self.own(Path(row['requested'].replace('$CASE_ROOT', str(case_root))), provider_raw)
        self.plan = [(mode, row) for mode in (0, 1) for row in self.packet['records']]
        require(len(self.plan) == 16 and len({(mode, row['id']) for mode, row in self.plan}) == 16,
                'positive actor plan changed')
        self.report.update(status='running-positive-only', planned_workers=16,
                           actor_plan=[dict(mode=mode, case=row['id']) for mode, row in self.plan])
        self.save()

    def run(self):
        old = {}
        for mode, row in self.plan:
            record = row['source']
            source = Path(record['requested'].replace('$CASE_ROOT', str(self.case_root)))
            raw = self.source(record['git'], record['path'], current=False)
            exact(raw, record)
            if source in self.protected:
                require(read(source) == self.protected[source], 'staged source changed before edition switch')
                del self.protected[source]
                source.write_bytes(raw)
                self.protected[source] = raw
            else:
                self.own(source, raw)
            request = self.receiver.expected_request(row['id'])
            directory = self.out / ('mode-' + str(mode)) / row['id']
            directory.mkdir(mode=0o700, parents=True)
            request_path = directory / 'request.json'
            self.own(request_path, (json.dumps(request, sort_keys=True, separators=(',', ':'), allow_nan=False) + '\n').encode())
            argv = [self.runtime['interpreter']['invocation'], '-I', '-S', '-B',
                    *(['-O'] if mode else []), str(self.installed / 'captured_loader.py'),
                    str(self.installed / 'profile.json'), str(self.installed / 'bundle.json'), str(request_path)]
            actor = dict(case=row['id'], mode=mode, argv=argv, environment=self.runtime['environment'],
                         cwd=str(self.root), outcome='attempted', validated=False)
            self.guard('before:' + str(mode) + ':' + row['id'])
            logical, previous = self.interpreter_link
            require(link_identity(logical) == previous, 'interpreter invocation link changed')
            self.report['actors'].append(actor)
            self.save()
            try:
                result = self.process.run_process(argv, cwd=self.root, timeout=600,
                                                  env=self.runtime['environment'], binary=True)
            except BaseException as error:
                for name in ('stdout', 'stderr'):
                    value = getattr(error, name, b'') or b''
                    require(type(value) is bytes, 'process diagnostic type changed')
                    self.own(directory / (name + '.bin'), value)
                actor['outcome'] = type(error).__name__
                self.save()
                raise
            self.own(directory / 'stdout.bin', result.stdout)
            self.own(directory / 'stderr.bin', result.stderr)
            actor.update(outcome='completed', returncode=result.returncode, stdout_bytes=len(result.stdout),
                         stderr_bytes=len(result.stderr))
            self.report['workers_completed'] += 1
            self.save()
            validated = self.receiver.receive_success(row['id'], mode, sent_request=request,
                returncode=result.returncode, stdout=result.stdout, stderr=result.stderr)
            require(validated.wire == result.stdout, 'receiver discarded complete wire')
            actor['validated'] = True
            self.report['workers_validated'] += 1
            self.report['checked_queries_reported'] += 2
            if row['id'] == 'before/worker/2':
                old[mode] = result
            if row['id'] == 'after/worker/2':
                earlier = old[mode]
                try:
                    self.receiver.receive_success(row['id'], mode, sent_request=request,
                        returncode=earlier.returncode, stdout=earlier.stdout, stderr=earlier.stderr)
                except ValueError as error:
                    require(getattr(error, 'reason', None) == 'dependencies',
                            'old-edition wire refused for an unrelated cause')
                    self.report['association_refusals'].append(dict(mode=mode, old='before/worker/2',
                        offered_for=row['id'], kind='saved-old-wire-data-only'))
                else:
                    raise ValueError('old before-edition wire accepted as after edition')
            self.guard('after:' + str(mode) + ':' + row['id'])
        self.guard('final', full_external=True)
        require(self.report['workers_completed'] == self.report['workers_validated'] == 16
                and len(self.report['association_refusals']) == 2, 'positive-only gate incomplete')
        self.report['status'] = 'passed-sixteen-positive-workers-only'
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
        controller.report['status'] = 'failed-positive-controller'
        failure = dict(type=type(error).__name__, message=str(error))
        controller.report['first_failure'] = failure
        controller.report['failures'].append(failure)
        controller.save()
        raise


if __name__ == '__main__':
    main()
