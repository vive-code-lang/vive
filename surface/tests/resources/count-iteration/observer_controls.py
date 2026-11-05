#!/usr/bin/env python3
"""Manually qualify the C observer with independent stubs, not generated clients."""
import argparse
import json
import os
from pathlib import Path
import resource
import shutil
import signal
import stat
import sys

# Lower only the new child process's core limit, without preexec_fn or a shell.
if len(sys.argv) > 1 and sys.argv[1] == '--_exec':
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    if sys.argv[2] != '-':
        fd = os.open(sys.argv[2], os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600)
        os.dup2(fd, 1); os.close(fd)
    os.execv(sys.argv[3], sys.argv[3:])

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
MAX = '18446744073709551615'
MACROS = {'report': 'VIVE_OBSERVER_REPORT', 'preheader': 'VIVE_OBSERVER_PREHEADER',
          'M1': 'VIVE_OBSERVER_M1'}
ZERO = [0] * 10
INITIALIZERS = tuple(ROOT / path / '__init__.py' for path in
    ('surface', 'surface/tests', 'surface/tests/cross_layer'))


def require(condition, message):
    if not condition: raise RuntimeError(message)


def decode(text):
    def fields(pairs):
        result = {}
        for key, value in pairs:
            require(key not in result, 'duplicate JSON field')
            result[key] = value
        return result
    return json.loads(text, object_pairs_hook=fields)


def atomic(path, value):
    temp = path.with_name(path.name + '.tmp')
    temp.write_text(json.dumps(value, indent=2) + '\n'); temp.replace(path)


def same(actual, expected):
    require(type(actual) is type(expected), 'JSON type mismatch')
    if isinstance(expected, dict):
        require(actual.keys() == expected.keys(), 'JSON field mismatch')
        for key in expected: same(actual[key], expected[key])
    elif isinstance(expected, list):
        require(len(actual) == len(expected), 'JSON array length mismatch')
        for a, e in zip(actual, expected): same(a, e)
    else: require(actual == expected, 'JSON literal mismatch')


def error_text(abi, code, diagnostic):
    if not code: return ''
    if code == -signal.SIGABRT:
        diagnostic = {'different opaque native token': 'read/close received a different opaque native token',
            'exact live opened FILE': 'read/close does not refer to the exact live opened FILE',
            'only one open attempt': 'the finite observer allows only one open attempt'}.get(diagnostic, diagnostic)
        diagnostic = 'count-resource observer contract violation: ' + diagnostic
    elif diagnostic == 'public inputs followed by 10 provider controls':
        diagnostic = f"expected {1 if abi == 'M1' else 3} " + diagnostic
    elif diagnostic == 'invalid finite observer controls':
        diagnostic += ' (booleans, byte count or byte range)'
    return diagnostic + '\n'


def controls(**values):
    result = ZERO.copy()
    positions = {'open_refused': 0, 'open_code': 1, 'read_error_at': 2,
                 'read_code': 3, 'close_refused': 4, 'close_code': 5,
                 'byte_count': 6, 'byte0': 7, 'byte1': 8, 'byte2': 9}
    for name, value in values.items(): result[positions[name]] = value
    return result


def observation(abi, words, *, ok=True, after=None, events=(), acquired=0,
                reads=0, closes=0, finalized=0, live=0, before_open=None,
                after_open=None, read_live=(), before_close=None,
                after_close=None, exact=False, token=None):
    before = [91, 92, 93] if abi == 'report' else [91]
    actual_words = words[:len(before)]
    return {'ok': ok, 'words': actual_words if ok else [],
            'outputs_before': before,
            'outputs_after': (after if after is not None else actual_words),
            'events': list(events), 'acquisitions': acquired,
            'read_attempts': reads, 'close_attempts': closes,
            'finalizations': finalized, 'live': live,
            'physical': {'live_before_open': before_open,
                         'live_after_open': after_open,
                         'live_at_each_read': list(read_live),
                         'live_before_close': before_close,
                         'live_after_close': after_close,
                         'read_and_close_use_exact_opened_file': exact,
                         'logical_native_token': token}}


def define_cases():
    """Expected literals follow the authored stub, not observer output."""
    cases = []
    for abi in MACROS:
        def add(name, command, *, provider=None, expected=None, code=0,
                diagnostic='', extra_inputs=None):
            public = [str(command)] if abi == 'M1' else [str(command), '33', '44']
            if extra_inputs is not None: public = extra_inputs
            cases.append({'id': abi + '-' + name, 'abi': abi,
                          'public': public, 'controls': provider or ZERO,
                          'expected_returncode': code, 'stderr_exact': error_text(abi, code, diagnostic),
                          'expected_observation': expected})

        add('max-word', MAX, expected=observation(abi, [int(MAX), 33, 44]))
        add('leading-zero', '00017', expected=observation(abi, [17, 33, 44]))
        add('max-provider-word', 0, provider=controls(read_code=MAX),
            expected=observation(abi, [0, 33, 44]))
        initial = [91, 92, 93] if abi == 'report' else [91]
        partial = [777, 92, 93] if abi == 'report' else [777]
        add('false-partial', 1, expected=observation(abi, [], ok=False, after=partial))
        add('false-unchanged', 15, expected=observation(abi, [], ok=False, after=initial))
        for name, text in [('overflow', '18446744073709551616'), ('minus', '-1'),
                           ('plus', '+1'), ('leading-space', ' 17'),
                           ('trailing-space', '17 '), ('empty', ''),
                           ('hex', '0x11'), ('decimal-point', '17.0'),
                           ('newline', '17\n'), ('non-ascii-digit', '\u0661')]:
            add('public-' + name, text, code=2,
                diagnostic='invalid uint64 decimal public input 0')
        for name, text in [('overflow', '18446744073709551616'), ('minus', '-1'),
                           ('plus', '+1'), ('leading-space', ' 0'), ('empty', '')]:
            add('provider-' + name, 0, provider=controls(read_code=text), code=2,
                diagnostic='invalid uint64 decimal provider control 3')
        for name, provider in [('open-boolean', controls(open_refused=2)),
                               ('close-boolean', controls(close_refused=2)),
                               ('byte-count', controls(byte_count=4)),
                               ('used-byte', controls(byte_count=1, byte0=256)),
                               ('unused-byte', controls(byte2=256))]:
            add(name, 0, provider=provider, code=2,
                diagnostic='invalid finite observer controls')
        if abi != 'M1':
            add('second-input-overflow', 0, extra_inputs=['0', '18446744073709551616', '44'],
                code=2, diagnostic='invalid uint64 decimal public input 1')
            add('third-input-overflow', 0, extra_inputs=['0', '33', '18446744073709551616'],
                code=2, diagnostic='invalid uint64 decimal public input 2')
        add('missing-public-argument', 0, extra_inputs=[], code=2,
            diagnostic='public inputs followed by 10 provider controls')
        add('extra-public-argument', 0,
            extra_inputs=(['0', '33', '44', '99'] if abi != 'M1' else ['0', '99']),
            code=2, diagnostic='public inputs followed by 10 provider controls')
        for name, command, diagnostic in [
                ('wrong-read-token', 2, 'different opaque native token'),
                ('double-close', 3, 'exact live opened FILE'),
                ('second-open', 4, 'only one open attempt'),
                ('wrong-close-token', 10, 'different opaque native token'),
                ('reopen-after-close', 11, 'only one open attempt'),
                ('null-read-output', 12, 'invalid read output place'),
                ('null-open-output', 13, 'invalid open output places'),
                ('excess-reads', 14, 'read-attempt capacity exceeded')]:
            add(name, command, code=-signal.SIGABRT,
                diagnostic=diagnostic)

        closed = dict(acquired=1, closes=1, finalized=1, before_open=0,
                      after_open=1, before_close=1, after_close=0, exact=True, token=1)
        for error in [0, 64]:
            add('close-error-' + str(error), 5,
                provider=controls(close_refused=1, close_code=error),
                expected=observation(abi, [error, 0, 0],
                    events=['open:ok', 'close:err:' + str(error)], **closed))
        add('close-success', 5,
            expected=observation(abi, [0, 1, 0], events=['open:ok', 'close:ok'], **closed))
        add('leak-visible', 6,
            expected=observation(abi, [61, 62, 63], events=['open:ok'],
                acquired=1, live=1, before_open=0, after_open=1, token=1))
        for error in [0, 64]:
            add('open-error-' + str(error), 8,
                provider=controls(open_refused=1, open_code=error),
                expected=observation(abi, [error, 0, 0],
                    events=['open:err:' + str(error)], before_open=0, after_open=0))
        tape = controls(byte_count=3, byte0=2, byte1=7, byte2=11)
        add('three-real-reads', 7, provider=tape,
            expected=observation(abi, [2, 7, 11], reads=3, read_live=[1, 1, 1],
                events=['open:ok', 'read:ok:2', 'read:ok:7', 'read:ok:11', 'close:ok'], **closed))
        add('read-error-zero-no-position-advance', 7,
            provider=controls(byte_count=3, byte0=2, byte1=7, byte2=11,
                              read_error_at=2, read_code=0),
            expected=observation(abi, [2, 0, 7], reads=3, read_live=[1, 1, 1],
                events=['open:ok', 'read:ok:2', 'read:err:0', 'read:ok:7', 'close:ok'], **closed))
        add('real-eof-zero', 9, provider=tape,
            expected=observation(abi, [0, 3, 20], reads=4, read_live=[1, 1, 1, 1],
                events=['open:ok', 'read:ok:2', 'read:ok:7', 'read:ok:11',
                        'read:err:0', 'close:ok'], **closed))
        add('false-after-physical-close', 16,
            expected=observation(abi, [], ok=False, after=initial,
                events=['open:ok', 'close:ok'], **closed))
    return cases


def audit_check(stdout, stderr, case):
    rows = [decode(line) for line in stderr.splitlines()]
    require(len(rows) == 2, 'expected one actual tmpfile and one fclose')
    opened, closed = rows
    require(set(opened) == {'audit', 'fd', 'descriptor_live'} and
        set(closed) == {'audit', 'fd', 'same_file', 'descriptor_closed', 'stdout_bytes_before_close'},
        'libc audit fields mismatch')
    same(opened['audit'], 'open'); same(closed['audit'], 'close')
    for value in [opened['descriptor_live'], closed['same_file'], closed['descriptor_closed']]: same(value, True)
    require(type(opened['fd']) is int and opened['fd'] >= 0, 'invalid opened descriptor')
    same(closed['fd'], opened['fd'])
    same(closed['stdout_bytes_before_close'], len(stdout.encode()) if case['id'].endswith('leak-visible') else 0)
    return rows


def active_consumers(path):
    active = []
    for proc in Path('/proc').iterdir():
        if not proc.name.isdigit():
            continue
        try:
            try:
                if (proc/'exe').resolve(strict=True) == path:
                    active.append(int(proc.name))
                    continue
            except PermissionError:
                # Some container services are non-dumpable under the same UID.
                # Inspect their readable command identity before retiring ours.
                argv = (proc/'cmdline').read_bytes().split(b'\0')
                name = (proc/'comm').read_text().strip()
                require(argv and argv[0], 'cannot inspect protected process command')
                if Path(os.fsdecode(argv[0])).name == path.name or name == path.name[:15]:
                    active.append(int(proc.name))
            argv = (proc/'cmdline').read_bytes().split(b'\0')
            if os.fsencode(path) in argv:
                active.append(int(proc.name))
        except (FileNotFoundError, ProcessLookupError):
            continue
        except PermissionError:
            require(proc.stat().st_uid != os.getuid(), 'cannot inspect owned process before cleanup')
    return sorted(set(active))


class Run:
    def __init__(self, out):
        self.out, self.owned = out, set()
        out.mkdir(mode=0o700, parents=True); (out/'bin').mkdir(); (out/'logs').mkdir()
        self.sources = {}
        self.report = dict(format='count-resource-observer-controls-2', status='running', passed=False,
            scope='independent C stubs, not generated-client qualification', commands=[], cleanup=[],
            source_texts={},
            first_failure=None, source_unchanged_before_after=False)
        self.save()
        try:
            require(not any(p.exists() or p.is_symlink() for p in INITIALIZERS),
                    'unreviewed namespace initializer')
            from surface.tests.cross_layer import processes
            self.processes = processes
            paths = [Path(__file__).resolve(), HERE/'observer.c', HERE/'observer-target.c',
                     HERE/'observer-libc-audit.c', ROOT/'surface/tests/cross_layer/processes.py']
            require(Path(processes.__file__).resolve() == paths[-1], 'wrong process helper import')
            self.sources = {p: p.read_bytes() for p in paths}
            self.report['source_texts'] = {str(p.relative_to(ROOT)): b.decode() for p, b in self.sources.items()}
            self.save()
        except BaseException as error:
            self.failed(dict(stage='source-setup', error=str(error))); raise

    def save(self): atomic(self.out/'report.json', self.report)
    def guard(self):
        require(not any(p.exists() or p.is_symlink() for p in INITIALIZERS),
                'unreviewed namespace initializer')
        require(all(p.read_bytes() == b for p, b in self.sources.items()), 'test source changed')
    def failed(self, item):
        self.report.setdefault('failures', []).append(dict(item))
        if self.report['first_failure'] is None:
            self.report['first_failure'] = dict(item); atomic(self.out/'first-failure.json', item)
        self.report.update(status='failed', passed=False); self.save()

    def command(self, kind, label, argv, *, code=0, case=None, marker=None):
        item = dict(kind=kind, label=label, argv=list(map(str, argv)), cwd=str(self.out),
                    expected_returncode=code, timeout_seconds=30, status='running')
        stem = f"{len(self.report['commands']):03d}-{label}"
        output = self.out/'logs'/(stem+'.stdout')
        item['launcher_argv'] = [sys.executable, str(Path(__file__).resolve()), '--_exec',
                                str(output) if kind == 'audit' else '-', *item['argv']]
        self.report['commands'].append(item); self.save()
        try:
            self.guard()
            try:
                result = self.processes.run_process(item['launcher_argv'], cwd=self.out, timeout=30)
                stdout, stderr = result.stdout, result.stderr
                item['returncode'] = result.returncode
            except BaseException as error:
                stdout = getattr(error, 'stdout', getattr(error, 'output', '')) or ''
                stderr = getattr(error, 'stderr', '') or ''
                item.update(returncode=None, exception=type(error).__name__, error=str(error))
                raise
            finally:
                for name, value in [('stdout', locals().get('stdout', '')), ('stderr', locals().get('stderr', ''))]:
                    item[name] = value.decode('utf-8', 'backslashreplace') if isinstance(value, bytes) else value
                if kind == 'audit':
                    item['launcher_stdout'] = item['stdout']
                    item['stdout'] = output.read_text() if output.exists() else ''
                else: output.write_text(item['stdout'])
                (self.out/'logs'/(stem+'.stderr')).write_text(item['stderr']); self.save()
            self.guard(); require(item['returncode'] == code, 'unexpected process return code')
            stdout, stderr = item['stdout'], item['stderr']
            if case is not None:
                same(decode(stdout), case['expected_observation']) if code == 0 else same(stdout, '')
                if kind == 'audit':
                    same(item['launcher_stdout'], ''); item['libc_audit'] = audit_check(stdout, stderr, case)
                else: same(stderr, case['stderr_exact'])
            elif kind == 'macro': require(stdout == '' and marker in stderr, 'missing macro refusal')
            elif kind == 'build': same(stdout, ''); same(stderr, '')
            else: require(stdout != '' and stderr == '', 'missing metadata or unexpected stderr')
            item['status'] = 'passed'; self.save(); return stdout
        except BaseException as error:
            item.update(status='failed', error=str(error)); self.failed(item); raise

    def retire(self, path):
        if not path.exists() and not path.is_symlink(): return
        info = path.lstat()
        require(path in self.owned and path.resolve() == path and path.parent == self.out/'bin' and
                stat.S_ISREG(info.st_mode) and info.st_uid == os.getuid(), 'unknown cleanup output')
        active = active_consumers(path)
        require(not active, f'output still used by processes {active}')
        path.unlink()
        self.report['cleanup'].append(dict(path=str(path), bytes=info.st_size,
            allocated_bytes=info.st_blocks*512, active_processes=active, removed=True)); self.save()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifacts', type=Path, required=True)
    parser.add_argument('--cc', default='clang')
    args = parser.parse_args(); out = args.artifacts.absolute()
    require(out.resolve() == out and out.is_relative_to(ROOT/'.local') and out != ROOT/'.local'
            and not out.exists(), 'use a fresh canonical ignored .local directory')
    run = Run(out)
    try:
        require(Path('/proc/self/exe').exists(), 'this manual runner requires Linux /proc')
        cc, git = shutil.which(args.cc), shutil.which('git')
        require(cc is not None and git is not None, 'compiler or git not found')
        cc, git = str(Path(cc).resolve()), str(Path(git).resolve())
        cases = define_cases()
        require(len(cases) == len({c['id'] for c in cases}) == 139, 'missing or duplicate literal cases')
        atomic(out/'expectations.json', dict(source='independent target semantics, saved before test execution',
            cases=cases, libc=dict(opens=1, fcloses=1, same_FILE=True, descriptor_closed=True,
            ordinary_stdout_bytes_at_close=0, leak_stdout_bytes_at_close='entire flushed JSON byte length')))
        relative = out.relative_to(ROOT).as_posix()
        same(run.command('metadata', 'ignored', [git, '-C', ROOT, 'check-ignore', relative]), relative+'\n')
        run.report['git_HEAD_before'] = run.command('metadata', 'head-before', [git, '-C', ROOT, 'rev-parse', 'HEAD']).strip()
        run.report['compiler_version'] = run.command('metadata', 'compiler-version', [cc, '--version'])
        macros = [[], ['VIVE_OBSERVER_REPORT', 'VIVE_OBSERVER_PREHEADER'],
                  ['VIVE_OBSERVER_REPORT', 'VIVE_OBSERVER_M1'],
                  ['VIVE_OBSERVER_PREHEADER', 'VIVE_OBSERVER_M1'], list(MACROS.values())]
        for i, values in enumerate(macros):
            run.command('macro', f'macro-{i}', [cc, '-std=c11', *['-D'+v for v in values],
                '-fsyntax-only', HERE/'observer.c'], code=1, marker='Select exactly one VIVE_OBSERVER_REPORT')
        for abi, macro in MACROS.items():
            for profile in ['O0', 'O2', 'libc']:
                binary = out/'bin'/f'{abi}-{profile}.bin'; run.owned.add(binary)
                try:
                    extra = [HERE/'observer-libc-audit.c', '-Wl,--wrap=tmpfile', '-Wl,--wrap=fclose'] if profile == 'libc' else []
                    run.command('build', f'build-{abi}-{profile}', [cc, '-std=c11', '-Wall', '-Wextra', '-Werror',
                        '-O2' if profile == 'libc' else '-'+profile, '-D'+macro, HERE/'observer.c',
                        HERE/'observer-target.c', *extra, '-o', binary])
                    for case in cases:
                        if case['abi'] != abi: continue
                        if profile == 'libc' and not case['id'].endswith(('close-error-0', 'close-error-64', 'leak-visible')): continue
                        run.command('audit' if profile == 'libc' else 'case', profile+'-'+case['id'],
                            [binary, *case['public'], *map(str, case['controls'])],
                            code=case['expected_returncode'], case=case)
                finally: run.retire(binary)
        run.report['git_HEAD_after'] = run.command('metadata', 'head-after', [git, '-C', ROOT, 'rev-parse', 'HEAD']).strip()
        run.guard(); commands = run.report['commands']
        same({kind: sum(c['kind'] == kind for c in commands) for kind in ['case', 'audit', 'build', 'macro']},
             dict(case=278, audit=9, build=9, macro=5))
        require(not run.report.get('failures') and all(c['status'] == 'passed' for c in commands) and len(run.report['cleanup']) == 9 and
                not list((out/'bin').iterdir()), 'incomplete stages or output cleanup')
        run.report.update(status='passed-independent-observer-controls', passed=True,
            source_unchanged_before_after=True, limits=['Independent C stubs only; no generated-client qualification.',
            'Linux linker-wrapping/descriptor controls; no sanitizer, size, speed or token claim.'])
        run.save(); print(json.dumps(dict(status=run.report['status'], cases=139, native_observations=287)))
        return 0
    except BaseException as error:
        run.failed(dict(stage='runner', error=str(error))); raise
    finally:
        for path in sorted(run.owned):
            try: run.retire(path)
            except BaseException as error:
                run.failed(dict(stage='cleanup', path=str(path), error=str(error))); raise


if __name__ == '__main__':
    raise SystemExit(main())
