"""Join nominal record outcomes and replay the original publication and launch observations."""
import errno
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[3]
CORE = ROOT / 'core'
VIVE = ROOT / 'vive'
PACKET = ROOT / 'surface/tests/concurrency/record-outcome-workers'
SOURCE = PACKET.parent / 'scopes/records.vive'
TAPE = json.loads((PACKET / 'CASES.json').read_text())


class RecordOutcomeWorkers(unittest.TestCase):
    def test_records_and_booleans_survive_worker_local_edits(self):
        for case in TAPE['cases']:
            with self.subTest(case=case['id']):
                inputs = [str(x).lower() for x in case['semantic_inputs']]
                actual = json.loads(subprocess.check_output([VIVE, 'run', SOURCE, '--entry', 'run',
                                                              '--inputs', *inputs]))
                expected = case['expected']
                if expected['native_ok']:
                    tag, value = expected['words']
                    self.assertEqual(actual, dict(status='ok', result=dict(tag=['Ok', 'Err'][tag], payload=[value])))
                else:
                    self.assertEqual(actual, dict(status='err', result=None))

    @unittest.skipUnless(sys.platform.startswith('linux'), 'Uses the Linux pthread launch observer')
    def test_launch_refusal_is_distinct_from_worker_errors(self):
        actor = CORE / 'bench/concurrency'
        with tempfile.TemporaryDirectory() as temp:
            work = Path(temp)
            code, binary = work / 'unit.c', work / 'run'
            code.write_bytes(subprocess.check_output([CORE / '.lake/build/bin/nativeC', 'export',
                                                      SOURCE, 'observe', 'vive_pointer']))
            subprocess.run([os.environ.get('CC', 'cc'), '-std=c11', '-O2', '-pthread', '-Wl,--export-dynamic',
                            '-I', CORE / 'runtime', '-I', actor, actor / 'linux_launch_actor.c',
                            PACKET / 'host.c', code, '-ldl', '-o', binary], check=True)
            invalid_flag = subprocess.check_output([binary, 'admit', '1', '2', '0', '0', '2', '0'])
            self.assertEqual(list(map(int, invalid_flag.split())),
                             [0, *TAPE['failure_publication']['pointer_words'], 0, 0, 0, 0, 0, 0])
            for policy, cases in [('admit', TAPE['cases']), ('refuse', TAPE['native_only_controls'])]:
                events = [1, 1, 1, 1, 1, 0] if policy == 'admit' else [1, 0, 0, 0, 0, errno.EAGAIN]
                for case in cases:
                    with self.subTest(case=case['id']):
                        actual = subprocess.check_output([binary, policy, *map(str, case['inputs'])])
                        expected = case['expected']
                        self.assertEqual(list(map(int, actual.split())),
                                         [int(expected['native_ok']), *expected['pointer_words'], *events])

    def test_nested_matches_require_the_declared_cases_and_payload_types(self):
        source = SOURCE.read_text()
        other = 'record Other point:Point mark:Work derive copy forget\n' + source
        with tempfile.TemporaryDirectory() as temp:
            file = Path(temp) / 'worker.vive'
            for text, reason in [
                (other.replace('reply:Result<Frame,Code>', 'reply:Result<Other,Code>'), 'expected Other, found Frame'),
                (source.replace('Empty => total = value', ''), "missing Envelope arm 'Empty'"),
                (source.replace('Empty => total = 200 + code', 'Empty => return Err(reason)'), 'expects Launch'),
            ]:
                with self.subTest(reason=reason):
                    file.write_text(text)
                    result = subprocess.run([VIVE, 'check', file], capture_output=True, text=True)
                    self.assertEqual(result.returncode, 1, result)
                    self.assertIn(reason, result.stderr)
