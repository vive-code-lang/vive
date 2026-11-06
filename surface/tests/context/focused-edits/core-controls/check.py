#!/usr/bin/env python3
"""Admission/interface controls, separate from edited-program execution."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import signal
import stat
import subprocess
import sys
import time

ROOT = next(p for p in Path(__file__).resolve().parents
            if (p / 'AGENTS.md').is_file() and (p / 'surface/AGENTS.md').is_file())
PUBLIC = 'surface/tests/context/focused-edits/core-controls/'
FREEZE = '59131054b24e342f4724e291d33449525269212b'
BUILD = '4dbeef4ffe4990f2179bae07af820f1d0b80f5a7'
BUILD_TREE = 'de649e8b1aca8aed3fb56dd483750838c222d7fa'
OBJECTS = {'baseline.vive': 'bd3273b6fca65347384487e393435bd6f513f65b',
           'provider.vive': 'aa3cdb92e5f1d93ce57dcd991b9fdff7f07fb614',
           'manifest.json': '87125c98626fb02f48ee5b0877d9580272aec0c5',
           'materialized.json': '47ae5ca5997ae0ea51c1be2387d8bcbd698c0b20'}
DOCS = {'core/spec/SPEC.md', 'core/spec/SPEC.html'}
ENV = {'PATH': '/usr/bin:/bin', 'LANG': 'C.UTF-8', 'LC_ALL': 'C.UTF-8', 'TZ': 'UTC'}
LIMITS = ('Admission/interface only: 12 before/after inputs, three refusal intents, '
          '12 public snapshots. Shared baseline/E02 byte reuse is not distinct behavior. '
          'All 19 runtime rows, negative diagnostic causes, static guarantee gaps, '
          'Reference/native/grants/C ABI/costs remain unqualified. Tool file guards '
          'are trusted correspondence checks, not a cryptographic execution seal.')


def need(value, message):
    if not value:
        raise ValueError(message)


def same(actual, expected, message):
    def equal(a, b):
        if type(a) is not type(b):
            return False
        if isinstance(a, dict):
            return a.keys() == b.keys() and all(equal(a[k], b[k]) for k in a)
        if isinstance(a, (list, tuple)):
            return len(a) == len(b) and all(equal(x, y) for x, y in zip(a, b))
        return a == b
    need(equal(actual, expected), message)


def blob(data):
    return hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()


def decode(data, integers=True):
    def pairs(items):
        result = {}
        for key, value in items:
            need(key not in result, 'duplicate JSON key')
            result[key] = value
        return result
    def reject(value):
        raise ValueError('non-integer JSON number: ' + value)
    return json.loads(data.decode('utf-8'), object_pairs_hook=pairs,
                      parse_float=reject if integers else float, parse_constant=reject)


def regular(path):
    need(path.is_absolute() and path.resolve() == path, 'noncanonical file: ' + str(path))
    before = path.lstat()
    need(stat.S_ISREG(before.st_mode), 'not a regular file: ' + str(path))
    identity = lambda s: [s.st_dev, s.st_ino, s.st_size, s.st_mtime_ns, s.st_ctime_ns,
                          stat.S_IMODE(s.st_mode)]
    data = path.read_bytes()
    same(identity(path.lstat()), identity(before), 'file changed during read: ' + str(path))
    return data, identity(before)


def formal(name, ty, mask, value=False):
    result = dict(name=name, ty=ty, entry=mask[0], ok=mask[1], err=mask[2], loanFrom=None)
    if value:
        result['valueInput'] = True
    return result


def expected_interface():
    word, reader = dict(kind='word'), dict(kind='nominal', name='Reader', arguments=[])
    output = lambda name: formal(name, word, [False, True, False])
    def proc(name, formals):
        return dict(name=name, params=[], keyParams=[], orderParams=[], formals=formals)
    result = [proc(name, [formal('limit', word, [True, True, True], True),
                          output('tag'), output('payload')]) for name in ('idle', 'run')]
    result += [proc(name, [formal('resource', reader, mask),
                           formal('data', word, [False, True, True])]) for name, mask in
               [('open_reader', [False, True, False]), ('read_reader', [True, True, True]),
                ('close_reader', [True, False, False])]]
    return dict(procedures=result, nominals=[dict(name='Reader', params=[], resource=True,
                hostOwned=False, anchor=None, constructible=False, fields=[])])


def replace(data, changes):
    for item in changes:
        old, new = item['old'].encode(), item['new'].encode()
        need(data.count(old) == 1, 'replacement must select exactly one old block')
        data = data.replace(old, new, 1)
    return data


class Receiver:
    def __init__(self, args):
        self.args = args
        self.out = args.artifacts.absolute()
        need(self.out.resolve() == self.out and self.out.is_relative_to(ROOT / '.local') and
             self.out != ROOT / '.local', 'use a fresh canonical owned .local task directory')
        self.out.mkdir(mode=0o700, parents=False, exist_ok=False)
        self.protected, self.tools, self.units = {}, {}, []
        self.data = dict(format='focused-Core-admission-interface/1', status='running',
                         source_revision=args.source_revision, fixture_revision=FREEZE,
                         limits=LIMITS, environment=ENV, git_commands=[], actors=[], guards=[],
                         files=[], first_failure=None, failures=[], completed=[],
                         negative_cause_confirmation='not-machine-qualified; Root review required')
        self.save()

    def save(self):
        temporary = self.out / 'report.json.tmp'
        temporary.write_text(json.dumps(self.data, indent=2, sort_keys=True) + '\n')
        temporary.replace(self.out / 'report.json')

    def git(self, *args):
        row = dict(argv=['git', *map(str, args)], cwd=str(ROOT), environment=ENV,
                   outcome='attempted')
        self.data['git_commands'].append(row)
        self.save()
        done = subprocess.run(row['argv'], cwd=ROOT, env=ENV, capture_output=True, timeout=30)
        row.update(returncode=done.returncode, stdout=done.stdout.decode(), stderr=done.stderr.decode(),
                   outcome='completed')
        self.save()
        need(done.returncode == 0, 'Git failed: ' + repr(row['argv']))
        return done.stdout

    def protect(self, path, role, expected=None):
        data, identity = regular(path)
        if expected is not None:
            same(data.hex(), expected.hex(), 'protected bytes differ: ' + str(path))
        self.protected[path] = (data, identity)
        self.data['files'].append(dict(path=str(path), role=role, blob=blob(data),
                                       bytes=len(data), identity=identity))
        return data

    def guard(self, phase, binaries=False):
        same(self.git('rev-parse', 'HEAD').decode().strip(), self.args.source_revision, 'HEAD moved')
        same(self.git('status', '--porcelain', '--untracked-files=normal'), b'', 'dirty source HEAD')
        for path, (data, identity) in self.protected.items():
            actual, current = regular(path)
            same(current, identity, 'protected identity changed: ' + str(path))
            same(blob(actual), blob(data), 'protected bytes changed: ' + str(path))
        for path, expected in self.tools.items():
            current = path.lstat()
            actual = [current.st_dev, current.st_ino, current.st_size, current.st_mtime_ns,
                      current.st_ctime_ns, stat.S_IMODE(current.st_mode)]
            need(stat.S_ISREG(current.st_mode) and path.resolve() == path, 'redirected Core tool')
            same(actual, expected['identity'], 'Core tool identity changed')
            if binaries:
                data, _ = regular(path)
                same(blob(data), expected['blob'], 'Core tool binary object changed')
        self.data['guards'].append(dict(phase=phase, binary_objects_rechecked=binaries))
        self.save()

    def setup(self):
        need(re.fullmatch('[0-9a-f]{40}', self.args.source_revision), 'require exact producing Git pin')
        same(self.git('check-ignore', str(self.out.relative_to(ROOT))).strip(),
             str(self.out.relative_to(ROOT)).encode(), 'task directory must be ignored')
        self.guard('initial')
        producer = Path(__file__).resolve()
        relative = producer.relative_to(ROOT).as_posix()
        same(relative, PUBLIC + 'check.py', 'promote and commit this receiver before execution')
        self.protect(producer, 'Git-bound-producing-receiver', self.git('show', 'HEAD:' + relative))
        inputs = self.out / 'inputs'
        inputs.mkdir()
        frozen = {}
        for name, expected in OBJECTS.items():
            path = PUBLIC + name
            data = self.git('show', FREEZE + ':' + path)
            same(blob(data), expected, 'wrong frozen control Git object')
            self.protect(ROOT / path, 'current-frozen-control', data)
            copy = inputs / name
            copy.write_bytes(data)
            self.protect(copy, 'retained-frozen-control', data)
            frozen[name] = data
        source_path = 'surface/tests/context/focused-edits/cases.json'
        source = self.git('show', '46f73cb9fe27816b219243a5811e2b0827c63385:' + source_path)
        same(blob(source), '030694ab131eed7fe01842c65a2f20968977ba67', 'wrong Source task oracle')
        self.protect(ROOT / source_path, 'frozen-Source-task-contract', source)
        (inputs / 'Source-cases.json').write_bytes(source)
        self.protect(inputs / 'Source-cases.json', 'retained-Source-task-contract', source)
        build_path = self.args.build_report.absolute()
        build_bytes = self.protect(build_path, 'actual-existing-build-receipt')
        build = decode(build_bytes, integers=False)
        same([build[k] for k in ('status', 'revision', 'core_tree', 'exit_code', 'cwd')],
             ['passed', BUILD, BUILD_TREE, 0, str(ROOT / 'core')], 'wrong actual build receipt')
        same(build['command'][-4:], ['build', 'vive', 'declarations', 'nativeC'], 'wrong built targets')
        (inputs / 'build.json').write_bytes(build_bytes)
        self.protect(inputs / 'build.json', 'retained-build-receipt', build_bytes)
        same(self.git('rev-parse', BUILD + ':core').decode().strip(), BUILD_TREE, 'wrong build Core tree')
        names = self.git('diff', '--name-only', BUILD, 'HEAD', '--', 'core').decode().splitlines()
        need(set(names) <= DOCS, 'current Core differs from actual build beyond reviewed spec documents')
        delta = self.git('diff', '--binary', BUILD, 'HEAD', '--', 'core')
        (inputs / 'core-docs-only.diff').write_bytes(delta)
        self.protect(inputs / 'core-docs-only.diff', 'reviewed-current-vs-build-delta', delta)
        self.data['build_provenance'] = dict(actual=build, receipt_blob=blob(build_bytes),
            current_core_tree=self.git('rev-parse', 'HEAD:core').decode().strip(),
            changed_paths=names, claim='trusted existing-build correspondence; whole trees may differ')
        for name in ('vive', 'declarations', 'nativeC'):
            path = ROOT / 'core/.lake/build/bin' / name
            data, identity = regular(path)
            need(os.access(path, os.X_OK) and data.startswith(b'\x7fELF'), 'not an executable Core ELF')
            self.tools[path] = dict(identity=identity, blob=blob(data), bytes=len(data))
        self.data['tools'] = {str(k): v for k, v in self.tools.items()}
        recipes = decode(frozen['manifest.json'])['cases']
        inventory = decode(frozen['materialized.json'])['units']
        need(len(recipes) == 6 and len(inventory) == 15, 'changed six-task/15-unit plan')
        expected = {}
        for case in recipes:
            before = replace(frozen['baseline.vive'], case['prepare'])
            expected[(case['id'], 'before')] = before
            expected[(case['id'], 'after')] = replace(before, case['after'])
            if 'bad_neighbor' in case:
                need(case['bad_neighbor']['base'] == 'before', 'unsupported refusal materialization')
                expected[(case['id'], 'bad')] = replace(before, case['bad_neighbor']['replace'])
        same(len(expected), 15, 'duplicate/changed materializations')
        seen = set()
        for row in inventory:
            key = (row['case'], row['kind'])
            need(key in expected and key not in seen, 'missing/duplicate materialized unit')
            seen.add(key)
            same(row['path'], 'fixtures/' + row['case'] + '/' + row['kind'] + '.vive', 'unsafe fixture path')
            data = expected[key]
            same([blob(data), len(data)], [row['blob'], row['bytes']], 'frozen output blob/size mismatch')
            path = self.out / row['path']
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
            self.protect(path, 'frozen-materialized-' + row['kind'], data)
            provider = path.parent / 'provider.vive'
            if not provider.exists():
                provider.write_bytes(frozen['provider.vive'])
                self.protect(provider, 'unchanged-typed-Reader', frozen['provider.vive'])
            self.units.append(dict(row, absolute=str(path), provider=str(provider)))
        same(seen, set(expected), 'incomplete materializations')
        same(sum(r['kind'] != 'bad' for r in self.units), 12, 'changed valid actor count')
        self.data['units'] = self.units
        self.data['byte_reuse'] = {str(row['path']): row['blob'] for row in self.units}
        self.guard('all15-materializations-verified-before-any-target', binaries=True)

    def actor(self, unit, query=False):
        label = unit['case'] + '-' + unit['kind'] + ('-snapshot' if query else '-check')
        directory = self.out / 'actors' / label
        directory.mkdir(parents=True)
        tool = ROOT / 'core/.lake/build/bin' / ('declarations' if query else 'vive')
        argv = [str(tool), '--snapshot' if query else 'check', unit['absolute']]
        self.guard('before-' + label)
        row = dict(label=label, argv=argv, cwd=str(ROOT / 'core'), environment=ENV,
                   outcome='attempted', stdout=str(directory / 'stdout'), stderr=str(directory / 'stderr'))
        self.data['actors'].append(row)
        self.save()
        start = time.monotonic()
        with subprocess.Popen(argv, cwd=ROOT / 'core', env=ENV, stdout=subprocess.PIPE,
                              stderr=subprocess.PIPE, stdin=subprocess.DEVNULL,
                              start_new_session=True) as child:
            try:
                stdout, stderr = child.communicate(timeout=120)
                row.update(returncode=child.returncode, outcome='completed')
            except BaseException as error:
                try:
                    os.killpg(child.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
                stdout, stderr = child.communicate()
                row.update(returncode=child.returncode, outcome='interrupted-or-timeout', error=repr(error))
                Path(row['stdout']).write_bytes(stdout)
                Path(row['stderr']).write_bytes(stderr)
                self.save()
                raise
        Path(row['stdout']).write_bytes(stdout)
        Path(row['stderr']).write_bytes(stderr)
        row.update(elapsed_seconds=time.monotonic() - start,
                   stdout_bytes=len(stdout), stderr_bytes=len(stderr),
                   stdout_blob=blob(stdout), stderr_blob=blob(stderr))
        self.save()
        self.guard('after-' + label)
        if unit['kind'] == 'bad':
            same([row['returncode'], stdout], [1, b''], 'bad neighbor was not an ordinary Core rejection')
            need(bool(stderr.strip()), 'bad neighbor lacks its diagnostic')
            row['refusal'] = 'exit1 observed; intended causal diagnostic requires Root review'
        else:
            same([row['returncode'], stderr], [0, b''], 'valid input rejected or wrote diagnostic')
            if query:
                value = decode(stdout)
                same(value, dict(version=1, entry=unit['absolute'], interface=expected_interface(),
                    sources=[[unit['absolute'], regular(Path(unit['absolute']))[0].decode()],
                             [unit['provider'], regular(Path(unit['provider']))[0].decode()]]),
                     'public snapshot/val masks/Reader boundary/ordered closure differs')
            else:
                need(re.fullmatch(rb'checked 10 procedures\n', stdout) is not None,
                     'unexpected compiled Core check response')
        self.data['completed'].append(label)
        self.save()

    def run(self):
        self.setup()
        for unit in self.units:
            self.actor(unit)
        for unit in self.units:
            if unit['kind'] != 'bad':
                self.actor(unit, query=True)
        same(len(self.data['completed']), 27, 'incomplete15-check/12-query plan')
        self.guard('final', binaries=True)
        self.data.update(status='completed-valid12-interface12-refused3-cause-review-pending',
                         counts=dict(Core_checks=15, expected_valid=12, refused=3, snapshots=12),
                         runtime='not-run')
        self.save()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source-revision', required=True)
    parser.add_argument('--build-report', type=Path, required=True)
    parser.add_argument('--artifacts', type=Path, required=True)
    args = parser.parse_args()
    receiver = Receiver(args)
    try:
        receiver.run()
    except BaseException as error:
        failure = dict(type=type(error).__name__, message=str(error),
                       last_actor=receiver.data['actors'][-1]['label'] if receiver.data['actors'] else None)
        receiver.data['first_failure'] = failure
        receiver.data['failures'].append(failure)
        receiver.data['status'] = 'failed'
        try:
            receiver.guard('failure-final', binaries=True)
        except BaseException as final_error:
            receiver.data['failures'].append(dict(type=type(final_error).__name__, message=str(final_error)))
        receiver.save()
        print(str(error), file=sys.stderr)
        return 1
    print(receiver.data['status'])
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
