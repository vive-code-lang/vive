"""Independent local Source IO controls; a harness timeout is a failed check."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[3]
PACKET = ROOT / 'surface/tests/modules/io-cases.json'
CHILD = r'''
import json, os, sys
from pathlib import Path
sys.dont_write_bytecode = True
sys.path.insert(0, sys.argv[1])
from surface.tests.native import Diagnostic, load
from surface.tools.authored_source import Graph
root, change = Path(sys.argv[2]), sys.argv[3]
entry, dependency = root / 'entry.vive', root / 'values.vive'
if change == 'symlink' or change == 'final-import-retarget':
    original = root / 'a.vive'
    dependency.rename(original)
    dependency.symlink_to(original.name)
    (root / 'b.vive').write_bytes(original.read_bytes())
if change in ('initial-root-fifo','initial-import-fifo','initial-root-directory'):
    target = dependency if change == 'initial-import-fifo' else entry
    target.unlink()
    if change == 'initial-root-directory': target.mkdir()
    else: os.mkfifo(target)
if change == 'oversized-root':
    entry.write_bytes(entry.read_bytes() + b'/*' + b'x' * 65536 + b'*/')
try:
    load(entry)
    graph = Graph(entry, entry.read_bytes())
    if change in ('final-root-fifo','final-import-fifo'):
        target = entry if change == 'final-root-fifo' else dependency
        target.unlink(); os.mkfifo(target)
    if change == 'final-import-retarget':
        dependency.unlink(); dependency.symlink_to('b.vive')
    result = dict(status='checked', unchanged=graph.unchanged())
except Diagnostic as error:
    result = dict(status='rejected', code=error.code)
print(json.dumps(result, sort_keys=True))
'''


@unittest.skipUnless(hasattr(os, 'mkfifo'), 'local FIFO controls require mkfifo')
class ModuleSourceIO(unittest.TestCase):
    def test_frozen_source_file_availability(self):
        packet = json.loads(PACKET.read_text())
        self.assertEqual([case['id'] for case in packet['cases']], ['IO0' + str(i) for i in range(1,10)])
        for case in packet['cases']:
            with self.subTest(case=case['id']), tempfile.TemporaryDirectory(prefix='vive-source-io-') as directory:
                root = Path(directory)
                (root / 'entry.vive').write_text(packet['source'], encoding='utf-8')
                (root / 'values.vive').write_text(packet['dependency'], encoding='utf-8')
                command = [sys.executable, '-I', '-S', '-B', *(['-O'] if sys.flags.optimize else []),
                           '-c', CHILD, str(ROOT), str(root), case['change']]
                try:
                    result = subprocess.run(command, cwd=root, capture_output=True, timeout=2)
                except subprocess.TimeoutExpired:
                    # subprocess.run kills and reaps its owned child before raising.
                    result = None
                if result is None:
                    self.fail('Source IO blocked; parent timeout is not a compiler refusal')
                self.assertEqual(result.returncode, 0, result.stderr.decode(errors='replace'))
                self.assertEqual(result.stderr, b'')
                expected = {'status': 'checked', 'unchanged': True} if case['id']=='IO09' else case['expected']
                self.assertEqual(json.loads(result.stdout), expected)


if __name__ == '__main__': unittest.main()
