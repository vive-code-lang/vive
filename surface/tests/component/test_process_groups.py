"""Test-process deadlines and interruptions must preserve collected diagnostics."""
import json
import os
from pathlib import Path
import subprocess
import sys
import unittest

from surface.tests.cross_layer.processes import run_process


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

    @unittest.skipUnless(Path('/proc').is_dir(), 'descendant state observation uses Linux procfs')
    def test_timeout_stops_inherited_child_group_and_preserves_partial_output(self):
        script = ('import subprocess,sys,time;'
                  'child=subprocess.Popen([sys.executable,"-c","import time;time.sleep(60)"]);'
                  'print(child.pid,flush=True);print("partial",file=sys.stderr,flush=True);time.sleep(60)')
        with self.assertRaises(subprocess.TimeoutExpired) as caught:
            run_process([sys.executable, '-c', script], timeout=0.5)
        self.assertEqual(caught.exception.stderr, 'partial\n')
        child = int(caught.exception.stdout.strip())
        status = Path('/proc') / str(child) / 'status'
        if status.exists():
            state = next(row for row in status.read_text().splitlines() if row.startswith('State:'))
            self.assertIn('\tZ', state, 'timed-out descendant still executes')


if __name__ == '__main__':
    unittest.main()
