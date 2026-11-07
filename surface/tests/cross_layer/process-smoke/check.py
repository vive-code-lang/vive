"""Prospective six-case runner; actual entrypoint requires fixed Root selection."""
import argparse
import os
from pathlib import Path
import signal
import subprocess
import sys
import threading
import time
import traceback
import types

HERE = Path(__file__).resolve().parent
support_path = HERE / 'support.py'
if support_path.is_symlink() or support_path.resolve(strict=True) != support_path:
    raise ValueError('noncanonical support source')
s = types.ModuleType('_owned_smoke_support')
s.__file__ = str(support_path)
exec(compile(support_path.read_bytes(), str(support_path), 'exec'), s.__dict__)


def own_children():
    raw = Path(f'/proc/self/task/{os.getpid()}/children').read_text().split()
    s.need(len(raw) <= 16 and all(word.isdecimal() and int(word) > 0 for word in raw), 'unknown kernel child list')
    values = [int(word) for word in raw]
    s.need(len(values) == len(set(values)), 'duplicate kernel child')
    return values


def reap_owned(seconds, known=()):
    """No signals. Only this process's exact children, after non-reaping exit."""
    deadline, rows = time.monotonic() + seconds, []
    while True:
        children = own_children()
        if not children:
            return dict(reaped=rows, unresolved=[])
        for pid in children:
            observed = os.waitid(os.P_PID, pid, os.WEXITED | os.WNOHANG | os.WNOWAIT)
            if observed is not None:
                s.need(observed.si_pid == pid, 'unexpected owned exit PID')
                actual, status = os.waitpid(pid, 0)
                s.need(actual == pid, 'unexpected reaped PID')
                rows.append(dict(pid=pid, known=pid in known, returncode=os.waitstatus_to_exitcode(status)))
        if time.monotonic() >= deadline:
            return dict(reaped=rows, unresolved=own_children())
        time.sleep(.01)


def metadata(raw, pid=None, ppid=None, pgrp=None):
    value = s.decode(raw)
    s.need(type(value) is dict and set(value) == {'pid', 'ppid', 'pgrp'}
           and all(type(v) is int and v > 0 for v in value.values()), 'invalid PID metadata')
    for key, expected in (('pid', pid), ('ppid', ppid), ('pgrp', pgrp)):
        s.need(expected is None or value[key] == expected, 'PID metadata association mismatch')
    return value


def peek_marker(path):
    # O_EXCL creation precedes buffered payload publication in the frozen child.
    with os.fdopen(os.open(path, os.O_RDONLY | os.O_CLOEXEC | os.O_NONBLOCK | os.O_NOFOLLOW), 'rb') as stream:
        s.need((os.fstat(stream.fileno()).st_mode & 0o170000) == 0o100000, 'nonregular interrupt marker')
        return stream.read(7)


def marker_ready(path):
    try:
        raw = peek_marker(path)
    except FileNotFoundError:
        return False
    s.need(type(raw) is bytes and len(raw) <= 6 and b'ready\n'.startswith(raw), 'malformed/oversized interrupt marker')
    if len(raw) < 6:
        return False
    s.need(s.raw_file(path) == b'ready\n', 'wrong completed interrupt readiness')
    return True


class Witness:
    def __init__(self, expected_argv, row, save):
        self.expected_argv, self.row, self.save = expected_argv, row, save
        self.process = None
        self.Popen, self.waitid, self.killpg = subprocess.Popen, os.waitid, os.killpg

    def __enter__(self):
        subprocess.Popen, os.waitid, os.killpg = self.launch, self.observe, self.kill
        return self

    def __exit__(self, *_):
        subprocess.Popen, os.waitid, os.killpg = self.Popen, self.waitid, self.killpg

    def launch(self, argv, **kwargs):
        s.need(self.process is None and list(argv) == self.expected_argv and kwargs['start_new_session'] is True
               and all(kwargs[k] == subprocess.PIPE for k in ('stdin', 'stdout', 'stderr')), 'unexpected Popen witness')
        self.process = self.Popen(argv, **kwargs)
        process = self.process
        original_wait = process.wait
        try:
            self.row['leader'] = dict(pid=process.pid, ppid=os.getpid(),
                                      pgrp=os.getpgid(process.pid), sid=os.getsid(process.pid))
            s.need(self.row['leader']['pgrp'] == self.row['leader']['sid'] == process.pid, 'child group/session mismatch')
            self.row['wait_results'] = []
            self.row['waitid_calls'] = self.row['group_signals'] = 0
            def wait(*args, **kw):
                result = original_wait(*args, **kw)
                self.row['wait_results'].append(result)
                self.save()
                return result

            process.wait = wait
            self.save()
            return process
        except BaseException as error:
            # Ownership has not transferred to the helper if this callback fails.
            if process.returncode is None:
                try:
                    self.killpg(process.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
            original_wait()
            raise error

    def observe(self, kind, pid, flags):
        s.need(self.process is not None and kind == os.P_PID and pid == self.process.pid
               and flags == os.WEXITED | os.WNOHANG | os.WNOWAIT, 'unexpected waitid witness')
        value = self.waitid(kind, pid, flags)
        self.row['waitid_calls'] += 1
        if value is not None and 'first_exited' not in self.row:
            self.row['first_exited'] = dict(pid=value.si_pid, code=value.si_code, status=value.si_status)
            self.save()
        return value

    def kill(self, pid, sig):
        s.need(self.process is not None and pid == self.process.pid and self.process.returncode is None
               and sig == signal.SIGKILL, 'unknown/reaped group signal')
        result = self.killpg(pid, sig)
        self.row['group_signals'] += 1
        self.save()
        return result


class SelfInterrupt:
    """Last-case coordination; its signal can target only the captured caller."""
    def __init__(self, directory, witness, row):
        self.directory, self.witness, self.row = directory, witness, row
        self.pid, self.lock = os.getpid(), threading.Lock()
        self.cancelled, self.thread = threading.Event(), None
        self.active, self.sent = True, False
        self.failure, self.late = None, 0

    def send_if_armed(self):
        with self.lock:
            if not self.active or self.cancelled.is_set() or self.sent:
                return False
            self.sent = True
            os.kill(self.pid, signal.SIGINT)
            return True

    def start(self):
        def send():
            try:
                deadline = time.monotonic() + 1
                while not self.cancelled.wait(.005):
                    s.need(time.monotonic() < deadline, 'SIGINT readiness deadline')
                    if ((self.directory / 'interrupt-ready').exists() and self.witness.process is not None
                            and self.row.get('waitid_calls', 0) > 0 and 'first_exited' not in self.row):
                        p = self.witness.process
                        metadata(s.raw_file(self.directory / 'leader.json'), pid=p.pid, ppid=self.pid, pgrp=p.pid)
                        if marker_ready(self.directory / 'interrupt-ready'):
                            self.send_if_armed()
                            return
            except BaseException as error:
                self.failure = dict(type=type(error).__name__, message=str(error))
        self.thread = threading.Thread(target=send, name='owned-self-SIGINT', daemon=False)
        self.thread.start()

    def finish(self):
        # I06 is last. A late signal is recorded, never allowed into a new case.
        def sink(*_):
            self.late += 1
        while True:
            try:
                signal.signal(signal.SIGINT, sink)
                break
            except KeyboardInterrupt:
                self.late += 1
        with self.lock:
            self.active = False
            self.cancelled.set()
        self.thread.join(timeout=2)
        self.row['self_signal'] = dict(target=self.pid, sent=self.sent, late=self.late,
                                       failure=self.failure, joined=not self.thread.is_alive())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root', type=Path, required=True)
    parser.add_argument('--revision', required=True)
    parser.add_argument('--out', type=Path, required=True)
    args = parser.parse_args()
    inputs = s.Inputs(args.root, args.revision)  # Refuses unset Root selection before OS initialization.
    out = args.out
    s.need(out.is_absolute() and out.resolve(strict=True) == out and out.is_dir()
           and out.parent == inputs.root / '.local/object-model-research'
           and out.name.startswith('linux-process-smoke-')
           and out.stat().st_uid == os.getuid() and stat_mode(out) == 0o700, 'unknown supervisor-owned output')
    owner = s.decode(s.raw_file(out / 'outer.json'))
    s.need(owner['schema'] == 'linux-process-smoke-supervisor/1' and owner['status'] == 'running'
           and type(owner['supervisor_pid']) is int and owner['supervisor_pid'] == os.getppid(), 'unknown actual supervisor association')
    report = dict(schema='linux-process-smoke-runner/1', status='preparing', revision=args.revision,
                  selection=s.ROOT_EXECUTION_SELECTION, initialization=inputs.initialization,
                  planned=[], cases=[], first_failure=None, source_inputs=[], provenance_commands=inputs.git_commands)
    save = lambda: s.save(out / 'report.json', report)
    try:
        for name in ('support.py', 'check.py', 'supervise.py'):
            inputs.keep(HERE / name)
        child_dir = out / 'children'
        child_dir.mkdir()
        children = s.decode(s.raw_file(inputs.packet / 'CHILDREN.json'))['files']
        s.need(len(children) == 5, 'wrong frozen child source count')
        for child in children:
            source = inputs.packet / child['path']
            target = child_dir / source.name
            with target.open('xb') as stream:
                stream.write(s.raw_file(source))
            inputs.keep(target, child['blob'])
        for case in inputs.cases['cases']:
            directory = out / 'cases' / case['id']
            directory.mkdir(parents=True)
            argv = [inputs.selection['interpreter']['logical'], '-I', '-B', '-S',
                    str(child_dir / Path(case['program']).name),
                    *(str(directory) if arg == '$CASE_ROOT' else arg for arg in case['args'])]
            report['planned'].append(dict(id=case['id'], argv=argv, cwd=str(directory), env=s.ENV,
                                         timeout=case['timeout_seconds'], binary=case['binary']))
        s.need(len(report['planned']) == 6, 'wrong registered case count')
        report.update(status='running', source_inputs=list(inputs.records.values()))
        save()
        helper = s.load_code(inputs.root / s.HELPER_PATH, '_reviewed_linux_process_helper', s.HELPER_BLOB)
        for case, plan in zip(inputs.cases['cases'], report['planned']):
            inputs.guard()
            directory = Path(plan['cwd'])
            row = dict(id=case['id'], status='started')
            report['cases'].append(row); save()
            actual, error, interrupt, coordination_error = None, None, None, None
            with Witness(plan['argv'], row, save) as witness:
                if case['id'].startswith('I06'):
                    signal.signal(signal.SIGINT, signal.default_int_handler)
                    signal.pthread_sigmask(signal.SIG_UNBLOCK, {signal.SIGINT})
                    interrupt = SelfInterrupt(directory, witness, row)
                    interrupt.start()
                try:
                    stdin = case['stdin']
                    value = None if stdin is None else bytes.fromhex(stdin['hex'])
                    actual = helper.run_process(plan['argv'], cwd=directory, env=s.ENV,
                        stdin=value, binary=case['binary'], timeout=case['timeout_seconds'])
                except BaseException as caught:
                    error = caught
                finally:
                    if interrupt is not None:
                        try:
                            interrupt.finish()
                        except BaseException as caught:
                            coordination_error = caught
            row['error'] = None if error is None else dict(type=type(error).__name__, message=str(error))
            row['leader_returncode'] = witness.process.returncode if witness.process else None
            result = actual if actual is not None else error
            for key in ('stdout', 'stderr'):
                value = getattr(result, key, None)
                if type(value) in (bytes, str):
                    path = directory / (key + ('.bin' if type(value) is bytes else '.txt'))
                    with path.open('xb') as stream:
                        stream.write(value if type(value) is bytes else value.encode('utf-8'))
                    row[key] = dict(type=type(value).__name__, file=s.fact(path))
                    inputs.keep(path)
            save()
            s.observe_result(case, actual, error, row['leader_returncode'])
            if actual is not None:
                s.need(s.same(actual.args, plan['argv']), 'returned command association mismatch')
            elif type(error) is subprocess.TimeoutExpired:
                s.need(s.same(error.cmd, plan['argv']), 'timeout command association mismatch')
            if coordination_error is not None:
                raise coordination_error
            if interrupt is not None:
                state = row['self_signal']
                s.need(state['joined'] and state['sent'] and state['late'] == 0 and state['failure'] is None,
                       'self-SIGINT coordination failed')
            s.need(row['group_signals'] == (0 if case['expected']['kind'] == 'CompletedProcess' else 1), 'wrong group signal count')
            if case['fork_descendants']:
                leader = witness.process.pid
                metadata(s.raw_file(directory / 'leader.json'), pid=leader, ppid=os.getpid(), pgrp=leader)
                desc = metadata(s.raw_file(directory / 'descendant.json'), ppid=leader, pgrp=leader)['pid']
                s.need(desc in own_children(), 'descendant not adopted by owned subreaper')
                cleanup = reap_owned(2, [desc])
                s.need(not cleanup['unresolved'] and cleanup['reaped'] == [dict(pid=desc, known=True, returncode=-9)], 'descendant cleanup/status mismatch')
                row['adopted'] = cleanup
                for name in ('leader.json', 'descendant.json', 'descendant-ready'):
                    inputs.keep(directory / name)
            if interrupt is not None:
                for name in ('leader.json', 'interrupt-ready'):
                    inputs.keep(directory / name)
            if case['id'].startswith('F05'):
                s.need(row.get('first_exited', {}).get('pid') == witness.process.pid
                       and row['first_exited']['status'] == 0, 'exited-leader WNOWAIT phase not reached')
            inputs.guard()
            report['source_inputs'] = list(inputs.records.values())
            row['status'] = 'passed-selected-smoke'; save()
        s.need(not own_children(), 'unreaped selected child remains')
        report.update(status='passed-six-finite-Linux-smokes', cases_passed=6, Popen_leaders=6,
                      adopted_descendants=2, group_SIGKILL=3, own_SIGINT=1)
    except BaseException as error:
        report['status'] = 'failed'
        if report['first_failure'] is None:
            report['first_failure'] = dict(type=type(error).__name__, message=str(error), traceback=traceback.format_exc())
        save()
        report['failure_cleanup'] = reap_owned(10)
    save()
    print(report['status'])
    return 0 if report['status'] == 'passed-six-finite-Linux-smokes' else 1


def stat_mode(path):
    return path.stat().st_mode & 0o7777


if __name__ == '__main__':
    raise SystemExit(main())
