"""Test-process deadlines and interruptions must preserve collected diagnostics."""
import json
import os
from pathlib import Path
import subprocess
import sys
import time
import unittest

from surface.tests.cross_layer.processes import run_process


def process_state(pid):
    try:
        # The parenthesized command name can contain spaces or parentheses.
        fields = (Path('/proc') / str(pid) / 'stat').read_text().rsplit(')', 1)[1].split()
    except (FileNotFoundError, ProcessLookupError):
        # A reaped process can vanish before open or during read.
        return None
    return fields[0], fields[19]  # state and start time (fields 3 and 22)


def wait_for_exit(pid, start, timeout=5):
    deadline = time.monotonic() + timeout
    while True:
        current = process_state(pid)
        if current is None or current[1] != start or current[0] in ('Z', 'X'):
            return True
        remaining = deadline - time.monotonic()
        if remaining <= 0:
            return False
        time.sleep(min(0.01, remaining))


@unittest.skipUnless(os.name == 'posix', 'test process groups require POSIX')
class ProcessGroups(unittest.TestCase):
    def test_completed_process_preserves_stdin_streams_and_return_status(self):
        text = 'literal $() and newlines\nsecond line\n'
        script = 'import sys;sys.stdout.write(sys.stdin.read());sys.stderr.write("note");sys.exit(7)'
        result = run_process([sys.executable, '-c', script], stdin=text, timeout=10)
        self.assertEqual((result.returncode, result.stdout, result.stderr), (7, text, 'note'))

    def test_interrupt_preserves_original_exception_and_collected_diagnostics(self):
        # Signal an isolated helper process, never the test runner. Reading
        # stdin to EOF ensures it has entered communicate before the signal.
        child = ('import os,signal,sys,time;sys.stdin.read();'
                 'print("interrupt stdout",flush=True);'
                 'print("interrupt stderr",file=sys.stderr,flush=True);'
                 'os.kill(os.getppid(),signal.SIGINT);time.sleep(60)')
        script = ('import json,sys\n'
                  'from surface.tests.cross_layer.processes import run_process\n'
                  'try:\n'
                  f'    run_process([sys.executable,"-c",{child!r}],stdin="ready",timeout=10)\n'
                  'except KeyboardInterrupt as error:\n'
                  '    print(json.dumps(dict(exception=type(error).__name__,args=error.args,\n'
                  '        stdout=getattr(error,"stdout",None),stderr=getattr(error,"stderr",None))))\n'
                  'else:\n'
                  '    raise SystemExit("child did not interrupt the helper")\n')
        result = subprocess.run([sys.executable, *(['-O'] * sys.flags.optimize), '-c', script],
                                cwd=Path(__file__).resolve().parents[3],
                                capture_output=True, text=True, timeout=15)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stderr, '')
        self.assertEqual(json.loads(result.stdout), {
            'exception': 'KeyboardInterrupt', 'args': [],
            'stdout': 'interrupt stdout\n', 'stderr': 'interrupt stderr\n'})

    @unittest.skipUnless(Path('/proc/self/stat').is_file(), 'descendant state observation uses Linux procfs')
    def test_timeout_stops_inherited_child_group_and_preserves_partial_output(self):
        script = ('import pathlib,subprocess,sys,time;'
                  'child=subprocess.Popen([sys.executable,"-c","import time;time.sleep(60)"]);'
                  'stat=pathlib.Path(f"/proc/{child.pid}/stat").read_text();'
                  'start=stat.rsplit(")",1)[1].split()[19];'
                  'print(child.pid,start,flush=True);print("partial",file=sys.stderr,flush=True);time.sleep(60)')
        with self.assertRaises(subprocess.TimeoutExpired) as caught:
            run_process([sys.executable, '-c', script], timeout=0.5)
        self.assertEqual(caught.exception.stderr, 'partial\n')
        pid, start = caught.exception.stdout.split()
        # Reaping the leader and draining the child's pipes does not wait
        # for the child to publish its final task state in procfs.
        self.assertTrue(wait_for_exit(int(pid), start), 'timed-out descendant still executes')

    @unittest.skipUnless(Path('/proc/self/stat').is_file(), 'descendant state observation uses Linux procfs')
    def test_exit_observer_rejects_a_live_child(self):
        child = subprocess.Popen([sys.executable, '-c', 'import time; time.sleep(60)'])
        try:
            state = process_state(child.pid)
            self.assertIsNotNone(state)
            self.assertFalse(wait_for_exit(child.pid, state[1], timeout=0.05))
        finally:
            child.kill()
            child.wait(timeout=5)
        self.assertTrue(wait_for_exit(child.pid, state[1], timeout=0))


if __name__ == '__main__':
    unittest.main()
