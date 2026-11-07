"""Pure protocol/lifecycle controls; no actual helper/child/FFI/thread effects."""
import ctypes
import hashlib
import json
from pathlib import Path
import signal
import subprocess
import sys
import types
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
BLOCKED = []


def audit(event, args):
    if (event in ('subprocess.Popen', 'os.kill', 'os.killpg', 'os.fork', 'os.exec', 'os.posix_spawn')
            or event.startswith('socket.') or event in ('ctypes.dlopen', 'ctypes.dlsym')):
        BLOCKED.append(event)
        raise AssertionError('actual OS effect forbidden')
    if event == 'exec' and ('/children/' in args[0].co_filename or args[0].co_filename.endswith('/cross_layer/linux_processes.py')):
        BLOCKED.append(args[0].co_filename)
        raise AssertionError('actual helper/child execution forbidden')
    if event == 'import' and args[0].startswith('surface'):
        BLOCKED.append(args[0])
        raise AssertionError('language/helper imports forbidden')


if __name__ == '__main__':
    sys.addaudithook(audit)


def load(name):
    path = HERE / (name + '.py')
    module = types.ModuleType('pure_' + name)
    module.__file__ = str(path)
    exec(compile(path.read_bytes(), str(path), 'exec'), module.__dict__)
    return module


runner = load('check')
s = runner.s
supervisor = load('supervise')
ROOT = next(p for p in HERE.parents if (p / 'AGENTS.md').is_file() and (p / 'surface/AGENTS.md').is_file())
CASES = s.decode((ROOT / 'surface/tests/cross_layer/process-smoke/CASES.json').read_bytes())['cases']


class Pure(unittest.TestCase):
    def refused(self, fn, *args, **kwargs):
        with self.assertRaises(ValueError):
            fn(*args, **kwargs)

    def test_all_six_complete_literal_transport_records(self):
        # Independent literal records; no simulated program/response supplies an answer.
        values = [(b'wire:\0\xff\r\nin:\0\x80\r\n', b'err:\xfe\0\r\n', 0),
                  ('α\nβ\nγ\n', 'é\n', 0), (b'status65\r\n', b'ordinary-status65\n', 65),
                  (b'leader-live\n', b'descendant-ready\n', -9),
                  (b'leader-exit\n', b'descendant-ready\n', 0),
                  (b'interrupt-ready\n', b'interrupt-stderr\r\n', -9)]
        for case, (stdout, stderr, rc) in zip(CASES, values):
            kind = case['expected']['kind']
            result, error = None, None
            if kind == 'CompletedProcess':
                result = subprocess.CompletedProcess(['fixed'], rc, stdout, stderr)
            elif kind == 'TimeoutExpired':
                error = subprocess.TimeoutExpired(['fixed'], 1, output=stdout, stderr=stderr)
            else:
                error = KeyboardInterrupt()
                error.stdout, error.stderr = stdout, stderr
            self.assertEqual(s.observe_result(case, result, error, rc), (stdout, stderr))

    def test_stream_status_error_and_type_mutants_refuse(self):
        case = CASES[0]
        out, err = b'wire:\0\xff\r\nin:\0\x80\r\n', b'err:\xfe\0\r\n'
        for result, failure, rc in [
            (subprocess.CompletedProcess([], True, out, err), None, True),
            (subprocess.CompletedProcess([], 1, out, err), None, 1),
            (subprocess.CompletedProcess([], 0, out[:-1], err), None, 0),
            (subprocess.CompletedProcess([], 0, out, err + b'x'), None, 0),
            (subprocess.CompletedProcess([], 0, out.decode('latin1'), err), None, 0),
            (None, RuntimeError('not a timeout'), 0)]:
            self.refused(s.observe_result, case, result, failure, rc)
        good = subprocess.TimeoutExpired([], 1, output=b'leader-live\n', stderr=b'descendant-ready\n')
        self.refused(s.observe_result, CASES[3], None, good, 0)
        wrong = subprocess.TimeoutExpired([], True, output=good.stdout, stderr=good.stderr)
        self.refused(s.observe_result, CASES[3], None, wrong, -9)
        good.process_cleanup_errors = [RuntimeError('cleanup')]
        self.refused(s.observe_result, CASES[3], None, good, -9)

    def test_JSON_and_PID_authority_are_exact(self):
        for raw in (b'{"x":1,"x":2}', b'{"x":NaN}', b'{"x":Infinity}'):
            self.refused(s.decode, raw)
        valid = b'{"pid":731,"ppid":700,"pgrp":731}'
        self.assertEqual(runner.metadata(valid, pid=731, ppid=700, pgrp=731)['pid'], 731)
        for raw in (valid.replace(b'731', b'true', 1), valid.replace(b'731', b'731.0', 1),
                    valid.replace(b'700', b'701'), valid[:-1]+b',"extra":1}'):
            self.refused(runner.metadata, raw, pid=731, ppid=700, pgrp=731)

    def test_unknown_Root_selection_refuses_before_effects(self):
        with patch.object(s, 'ROOT_EXECUTION_SELECTION', None), \
                patch.object(s, 'initialize_linux', side_effect=AssertionError('initialization before approval')):
            self.refused(s.Inputs, Path('/not-read'), 'f'*40)

    def test_variadic_ABI_reset_set_get_order_with_fake_libc(self):
        events = []
        class Prctl:
            def __call__(self, option, arg, *words):
                events.append(option)
                if option == 36:
                    self_outer.assertIs(type(arg), ctypes.c_ulong); self_outer.assertEqual(arg.value, 1)
                else:
                    self_outer.assertEqual(option, 37)
                    ctypes.cast(arg, ctypes.POINTER(ctypes.c_int)).contents.value = 1
                self_outer.assertTrue(all(type(x) is ctypes.c_ulong and x.value == 0 for x in words))
                return 0
        self_outer = self
        function = Prctl()
        def library(*args, **kwargs):
            events.append('libc'); return types.SimpleNamespace(prctl=function)
        with patch.object(s.sys, 'platform', 'linux'), patch.object(s.os, 'uname', return_value=types.SimpleNamespace(machine='x86_64')), \
                patch.object(s.signal, 'signal', side_effect=lambda *a: events.append('SIGCHLD-reset')), patch.object(s.ctypes, 'CDLL', side_effect=library):
            value = s.initialize_linux()
        self.assertEqual(events, ['SIGCHLD-reset', 'libc', 36, 37])
        self.assertEqual(function.argtypes, [ctypes.c_int]); self.assertIs(function.restype, ctypes.c_int)
        self.assertTrue(value['subreaper'])

    def test_host_or_reset_failure_cannot_reach_prctl(self):
        with patch.object(s.sys, 'platform', 'darwin'), patch.object(s.ctypes, 'CDLL', side_effect=AssertionError('wrong host')):
            self.refused(s.initialize_linux)
        with patch.object(s.sys, 'platform', 'linux'), patch.object(s.os, 'uname', return_value=types.SimpleNamespace(machine='x86_64')), \
                patch.object(s.signal, 'signal', side_effect=OSError('reset refused')), patch.object(s.ctypes, 'CDLL', side_effect=AssertionError('reset failed')):
            with self.assertRaisesRegex(OSError, 'reset refused'): s.initialize_linux()

    def test_owned_reaping_uses_WNOWAIT_then_exact_wait_no_signal(self):
        pending, events = [731, 732], []
        def observe(kind, pid, flags):
            self.assertIn(pid, pending); self.assertEqual(flags, s.os.WEXITED | s.os.WNOHANG | s.os.WNOWAIT)
            events.append(('WNOWAIT', pid)); return types.SimpleNamespace(si_pid=pid)
        def reap(pid, flags):
            self.assertEqual(events[-1], ('WNOWAIT', pid)); self.assertEqual(flags, 0)
            pending.remove(pid); events.append(('waitpid', pid)); return pid, 9
        with patch.object(runner, 'own_children', side_effect=lambda:list(pending)), patch.object(runner.os, 'waitid', side_effect=observe), \
                patch.object(runner.os, 'waitpid', side_effect=reap), patch.object(runner.time, 'sleep'):
            result = runner.reap_owned(2, [731,732])
        self.assertEqual(result['unresolved'], []); self.assertEqual([r['returncode'] for r in result['reaped']], [-9,-9])
        self.assertEqual(len(events), 4)

    def test_live_unknown_child_is_not_signalled_or_reaped(self):
        clock = [0.]
        with patch.object(runner, 'own_children', return_value=[731]), patch.object(runner.os, 'waitid', return_value=None), \
                patch.object(runner.os, 'waitpid', side_effect=AssertionError('live child reap')), \
                patch.object(runner.time, 'monotonic', side_effect=lambda:clock[0]), \
                patch.object(runner.time, 'sleep', side_effect=lambda delay:clock.__setitem__(0,clock[0]+delay)):
            result = runner.reap_owned(.02)
        self.assertEqual(result, dict(reaped=[],unresolved=[731]))

    def test_self_signal_cancel_one_shot_and_finish_sink(self):
        row, sent = {}, []
        witness = types.SimpleNamespace(process=None)
        with patch.object(runner.os, 'getpid', return_value=700), patch.object(runner.os, 'kill', side_effect=lambda *a:sent.append(a)):
            phase = runner.SelfInterrupt(Path('/not-read'), witness, row)
            self.assertTrue(phase.send_if_armed()); self.assertFalse(phase.send_if_armed())
            phase.thread = types.SimpleNamespace(join=lambda **kw:None, is_alive=lambda:False)
            with patch.object(runner.signal, 'signal'):
                phase.finish()
            self.assertFalse(phase.send_if_armed())
            second = runner.SelfInterrupt(Path('/not-read'), witness, {})
            second.cancelled.set(); self.assertFalse(second.send_if_armed())
        self.assertEqual(sent, [(700,signal.SIGINT)])
        self.assertEqual(row['self_signal'], dict(target=700,sent=True,late=0,failure=None,joined=True))

    def test_partial_marker_waits_for_complete_payload(self):
        path = Path('/not-opened/interrupt-ready')
        with patch.object(runner, 'peek_marker', side_effect=[b'',b'r',b'rea',b'ready',b'ready\n']), \
                patch.object(runner.s, 'raw_file', return_value=b'ready\n') as strict:
            for _ in range(4): self.assertFalse(runner.marker_ready(path))
            strict.assert_not_called()
            self.assertTrue(runner.marker_ready(path)); strict.assert_called_once_with(path)
        for bad in (b'x',b'ready\nx',b'readX',b'READY\n'):
            with patch.object(runner, 'peek_marker', return_value=bad):
                self.refused(runner.marker_ready,path)

    def test_witness_forwards_and_never_signals_a_reaped_group(self):
        calls = []
        process = types.SimpleNamespace(pid=731,returncode=None)
        def wait(): process.returncode=0; return 0
        process.wait=wait
        def launch(*a,**kw):calls.append((a,kw));return process
        with patch.object(runner.subprocess,'Popen',side_effect=launch), patch.object(runner.os,'waitid',return_value=None), \
                patch.object(runner.os,'killpg',side_effect=lambda *a:calls.append(a)), \
                patch.object(runner.os,'getpgid',return_value=731),patch.object(runner.os,'getsid',return_value=731):
            row={}
            with runner.Witness(['fixed'],row,lambda:None) as witness:
                actual=runner.subprocess.Popen(['fixed'],stdin=-1,stdout=-1,stderr=-1,start_new_session=True)
                self.assertIs(actual,process)
                self.assertIsNone(runner.os.waitid(s.os.P_PID,731,s.os.WEXITED|s.os.WNOHANG|s.os.WNOWAIT))
                self.assertEqual(actual.wait(),0)
                self.refused(runner.os.killpg,731,signal.SIGKILL)
        self.assertEqual(len(calls),1);self.assertEqual(row['wait_results'],[0])


if __name__ == '__main__':
    # Any accidental real thread start is a hard failure, not an allowed smoke.
    with patch.object(runner.threading.Thread, 'start', side_effect=AssertionError('actual thread forbidden')):
        result = unittest.TextTestRunner(verbosity=2).run(unittest.defaultTestLoader.loadTestsFromTestCase(Pure))
    report = dict(status='passed-pure-only' if result.wasSuccessful() and not result.skipped and not BLOCKED else 'failed',
        methods=result.testsRun, failures=len(result.failures), errors=len(result.errors), skipped=len(result.skipped),
        optimize=sys.flags.optimize, forbidden_real_events=BLOCKED, actual_helper_child_or_OS_smokes=0,
        limitation='Pure protocol/fake lifecycle/ABI argument tests; no actual helper, libc prctl, thread, process, signal or kernel proof.')
    print(json.dumps(report,indent=2));raise SystemExit(0 if report['status']=='passed-pure-only' else 1)
