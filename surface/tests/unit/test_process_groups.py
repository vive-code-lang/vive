"""Test-process deadlines must stop descendants without losing diagnostics."""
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
