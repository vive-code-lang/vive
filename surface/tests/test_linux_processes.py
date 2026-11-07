"""Deterministic transport/lifecycle tests: only fake processes/futures/pipes."""
import ast
import hashlib
import io
import json
from pathlib import Path
import signal
import sys
import types
import unittest
from unittest.mock import patch

if __name__ == '__main__':
    sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
BLOCKED = []


def guard(event, args):
    if event in ('subprocess.Popen', 'os.kill', 'os.killpg', 'os.fork', 'os.exec', 'os.posix_spawn') or event.startswith('socket.'):
        BLOCKED.append(event)
        raise AssertionError('real process/signal/network forbidden')
    if event == 'import' and args[0].startswith('surface'):
        BLOCKED.append(args[0])
        raise AssertionError('Surface/compiler/helper import forbidden')


if __name__ == '__main__':
    sys.addaudithook(guard)
SOURCE = (HERE / 'cross_layer/linux_processes.py').read_bytes()
helper = types.ModuleType('private_linux_processes')
exec(compile(SOURCE, str(HERE / 'cross_layer/linux_processes.py'), 'exec'), helper.__dict__)


class Input:
    def __init__(self, ctx):
        self.ctx, self.closed, self.written = ctx, False, []

    def write(self, value):
        self.ctx.events.append('stdin-write')
        if self.ctx.broken_input:
            raise BrokenPipeError()
        self.written.append(value)

    def flush(self):
        self.ctx.events.append('stdin-flush')

    def close(self):
        self.closed = True
        self.ctx.events.append('stdin-close')


class Process:
    pid = 731

    def __init__(self, ctx, kwargs):
        self.ctx, self.returncode = ctx, None
        self.stdin = Input(ctx)
        stream = lambda raw: (io.TextIOWrapper(io.BytesIO(raw), encoding='utf-8', newline=None)
                              if kwargs['text'] else io.BytesIO(raw))
        self.stdout, self.stderr = stream(ctx.stdout), stream(ctx.stderr)

    def communicate(self, *_):
        raise AssertionError('background communicate/reap forbidden')

    def poll(self):
        raise AssertionError('reaping poll forbidden')

    def wait(self):
        if self.ctx.role != 'caller' or not (self.ctx.exited_seen or self.ctx.killed or self.returncode is not None):
            raise AssertionError('wait before safe exit/cleanup phase')
        self.ctx.events.append('wait')
        self.returncode = -9 if self.ctx.killed else self.ctx.exitcode
        if self.ctx.wait_interrupt:
            self.ctx.wait_interrupt = False
            raise self.ctx.interrupt
        return self.returncode


class Future:
    def __init__(self, ctx, fn, args, ready):
        self.ctx, self.fn, self.args, self.ready = ctx, fn, args, ready
        self.ran, self.error = False, None

    def done(self):
        if not self.ran and (self.ctx.now >= self.ready or self.ctx.killed):
            self.ran = True
            self.ctx.role = 'io'
            try:
                self.fn(*self.args)
            except BaseException as error:
                self.error = error
            finally:
                self.ctx.role = 'caller'
        return self.ran

    def result(self):
        if not self.done():
            raise AssertionError('unexpected blocking future')
        if self.error is not None:
            raise self.error


class Executor:
    def __init__(self, ctx, max_workers):
        if max_workers != 3:
            raise AssertionError('three simultaneous IO tasks required')
        self.ctx, self.tasks = ctx, []

    def submit(self, fn, *args):
        future = Future(self.ctx, fn, args, self.ctx.ready[len(self.tasks)])
        self.tasks.append(future)
        return future

    def shutdown(self, wait):
        if wait is not True or not all(f.done() for f in self.tasks):
            raise AssertionError('IO not fully drained')
        self.ctx.events.append('IO-joined')


class Context:
    def __init__(self, *, stdout=b'out\r\n\xff', stderr=b'err\x00', ready=(0, 0, 0), exit_at=0,
                 exitcode=0, interrupt_sleep=False, wait_interrupt=False, broken_input=False, foreign_reap=False):
        vars(self).update(locals())
        self.now, self.role, self.events, self.launched, self.killed, self.exited_seen = 0., 'caller', [], 0, False, False
        self.interrupt = KeyboardInterrupt('fixed interrupt')

    def launch(self, args, **kwargs):
        if not kwargs['start_new_session'] or not all(kwargs[k] == helper.subprocess.PIPE for k in ('stdin', 'stdout', 'stderr')):
            raise AssertionError('owned group and three pipes required')
        self.launched += 1
        self.args, self.kwargs = args, kwargs
        self.process = Process(self, kwargs)
        return self.process

    def observe(self, kind, pid, flags):
        if (self.role != 'caller' or kind != helper.os.P_PID or pid != 731
                or flags != helper.os.WEXITED | helper.os.WNOHANG | helper.os.WNOWAIT):
            raise AssertionError('main non-reaping WNOWAIT observation required')
        if self.process.returncode is not None:
            raise AssertionError('observation after reap')
        self.events.append('WNOWAIT')
        if self.foreign_reap:
            self.process.returncode = 0
            raise ChildProcessError()
        self.exited_seen = self.now >= self.exit_at
        return types.SimpleNamespace(si_pid=731) if self.exited_seen else None

    def sleep(self, seconds):
        self.now += seconds
        if self.interrupt_sleep:
            self.interrupt_sleep = False
            raise self.interrupt

    def kill(self, pid, sig):
        if self.role != 'caller' or pid != 731 or sig != signal.SIGKILL or self.process.returncode is not None:
            raise AssertionError('signal after reap/wrong ownership')
        self.killed = True
        self.events.append('SIGKILL')

    def patches(self):
        return patch.multiple(helper, ThreadPoolExecutor=lambda **kwargs: Executor(self, **kwargs)), \
            patch.object(helper.subprocess, 'Popen', self.launch), patch.object(helper.os, 'waitid', self.observe), \
            patch.object(helper.os, 'killpg', self.kill), patch.object(helper.time, 'monotonic', lambda: self.now), \
            patch.object(helper.time, 'sleep', self.sleep), patch.object(helper.sys, 'platform', 'linux'), \
            patch.object(helper.signal, 'getsignal', lambda _: signal.SIG_DFL)


@unittest.skipUnless(sys.platform == 'linux', 'Linux-only process helper; no qualification on other hosts')
class Safety(unittest.TestCase):
    def call(self, ctx, **kwargs):
        from contextlib import ExitStack
        with ExitStack() as stack:
            for p in ctx.patches():
                stack.enter_context(p)
            return helper.run_process([Path('/owned/tool'), 'arg'], cwd='/owned', env={'A': 'B'}, **kwargs)

    def test_exact_binary_and_input(self):
        c = Context(); r = self.call(c, binary=True, stdin=b'in\r\n\x00\xff')
        self.assertEqual((r.stdout, r.stderr), (b'out\r\n\xff', b'err\x00'))
        self.assertEqual(c.process.stdin.written, [b'in\r\n\x00\xff']); self.assertTrue(c.process.stdin.closed)
        self.assertEqual((r.args, r.returncode), (['/owned/tool', 'arg'], 0)); self.assertNotIn('SIGKILL', c.events)

    def test_unicode_newlines_and_EOF(self):
        c = Context(stdout='α\r\nβ\rγ\n'.encode(), stderr='é\r\n'.encode())
        r = self.call(c, stdin='δ\r\n')
        self.assertEqual((r.stdout, r.stderr), ('α\nβ\nγ\n', 'é\n'))
        self.assertEqual(c.process.stdin.written, ['δ\r\n']); self.assertTrue(c.process.stdin.closed)
        c = Context(stdout=b'', stderr=b''); self.call(c, stdin=None)
        self.assertEqual(c.process.stdin.written, []); self.assertTrue(c.process.stdin.closed)

    def test_broken_input_still_drains(self):
        c = Context(broken_input=True); r = self.call(c, binary=True, stdin=b'x')
        self.assertEqual(r.stdout, c.stdout); self.assertTrue(c.process.stdin.closed)

    def test_timeout_kills_before_wait_and_keeps_full_wire(self):
        c = Context(ready=(0, .1, .2), exit_at=1)
        with self.assertRaises(helper.subprocess.TimeoutExpired) as caught:
            self.call(c, binary=True, stdin=b'x', timeout=.015)
        self.assertEqual((caught.exception.stdout, caught.exception.stderr), (c.stdout, c.stderr))
        self.assertEqual(c.events.count('SIGKILL'), 1); self.assertLess(c.events.index('SIGKILL'), c.events.index('wait'))

    def test_interrupt_preserves_original_and_unicode(self):
        c = Context(stdout='α\r\n'.encode(), stderr='ß'.encode(), exit_at=1, interrupt_sleep=True)
        with self.assertRaises(KeyboardInterrupt) as caught:
            self.call(c)
        self.assertIs(caught.exception, c.interrupt); self.assertEqual((caught.exception.stdout, caught.exception.stderr), ('α\n', 'ß'))
        self.assertLess(c.events.index('SIGKILL'), c.events.index('wait'))

    def test_exit_before_streams_keeps_leader_unreaped(self):
        c = Context(ready=(0, .02, .03)); r = self.call(c, binary=True)
        self.assertEqual(r.stdout, c.stdout); self.assertGreaterEqual(c.now, .03)
        self.assertEqual(c.events.count('wait'), 1); self.assertGreater(c.events.index('wait'), c.events.index('WNOWAIT'))

    def test_closed_streams_still_wait_for_exit_or_timeout(self):
        c = Context(exit_at=.025); self.call(c, binary=True)
        self.assertGreaterEqual(c.now, .025); self.assertNotIn('SIGKILL', c.events)
        c = Context(exit_at=1)
        with self.assertRaises(helper.subprocess.TimeoutExpired): self.call(c, binary=True, timeout=.015)
        self.assertLess(c.events.index('SIGKILL'), c.events.index('wait'))

    def test_interrupt_inside_final_wait_never_signals_reaped_id(self):
        c = Context(wait_interrupt=True)
        with self.assertRaises(KeyboardInterrupt) as caught: self.call(c, binary=True)
        self.assertIs(caught.exception, c.interrupt); self.assertNotIn('SIGKILL', c.events)
        self.assertEqual((caught.exception.stdout, caught.exception.stderr), (c.stdout, c.stderr))

    def test_foreign_reap_refuses_without_old_group_signal(self):
        c = Context(foreign_reap=True)
        with self.assertRaisesRegex(RuntimeError, 'reaped outside'): self.call(c, binary=True)
        self.assertNotIn('SIGKILL', c.events)

    def test_nonzero_exit_is_completed_not_transport_success(self):
        c = Context(exitcode=65); r = self.call(c, binary=True)
        self.assertEqual(r.returncode, 65); self.assertEqual(r.stderr, c.stderr)

    def test_platform_and_reaper_gates_precede_launch(self):
        faults = [(helper.sys, 'platform', 'darwin'), (helper.os, 'WNOWAIT', None),
                  (helper.os, 'waitid', None), (helper.signal, 'getsignal', lambda _: signal.SIG_IGN),
                  (helper.signal, 'getsignal', lambda _: (lambda *_: None))]
        from contextlib import ExitStack
        for owner, key, value in faults:
            c = Context()
            with self.subTest(key=key), ExitStack() as stack:
                for p in c.patches(): stack.enter_context(p)
                stack.enter_context(patch.object(owner, key, value))
                with self.assertRaisesRegex(RuntimeError, 'before launch'): helper.run_process(['/owned/tool'])
            self.assertEqual(c.launched, 0)

    def test_IO_functions_cannot_reap(self):
        tree = ast.parse(SOURCE)
        for fn in tree.body:
            if isinstance(fn, ast.FunctionDef) and fn.name in ('_drain', '_feed'):
                self.assertFalse(any(isinstance(n, ast.Attribute) and n.attr in ('wait', 'poll', 'communicate', 'waitid', 'waitpid') for n in ast.walk(fn)))


if __name__ == '__main__':
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(Safety)
    result = unittest.TextTestRunner(verbosity=2).run(suite)
    report = dict(status='passed-fake-only' if (result.wasSuccessful() and not BLOCKED
                  and not result.skipped and result.testsRun == 12) else 'failed-or-skipped',
                  methods=result.testsRun, failures=len(result.failures), errors=len(result.errors), skipped=len(result.skipped),
                  forbidden_real_operation_events=BLOCKED, optimize=sys.flags.optimize,
                  helper_bytes=len(SOURCE), helper_blob=hashlib.sha1(b'blob '+str(len(SOURCE)).encode()+b'\0'+SOURCE).hexdigest(),
                  qualification_scope='standalone fake-only; import/discovery is not qualification',
                  actual_child_launches_or_signals=0, actual_threads=0, actual_Core_Source_targets=0,
                  limitation='Fakes establish transport/lifecycle ordering, not real OS/pipe/signal qualification.')
    print(json.dumps(report, indent=2)); raise SystemExit(0 if report['status']=='passed-fake-only' else 1)
