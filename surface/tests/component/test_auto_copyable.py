"""Replay the shallow and deep record histories through the same exported graph."""
import ctypes as c
import json
from pathlib import Path
import tempfile
import unittest

from core.tests.integration.scalar_cases import workers
from surface.tools.native_frontend import request

HERE = Path(__file__).resolve().parents[1] / 'build/auto-copyable'


class Mixed(c.Structure):
    _fields_ = [('value', c.c_int64), ('counter', c.c_uint64), ('ready', c.c_bool)]


class Snapshot(c.Structure):
    _fields_ = [('value', Mixed), ('ready', c.c_uint8)]


class RepeatedRecordCalls(unittest.TestCase):
    def test_callee_reassignment_preserves_the_by_value_snapshot(self):
        cases = json.loads((HERE / 'CASES.json').read_text())['cases']
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / 'graph.vive'
            for row in cases:
                if row['source'] != 'records.vive':
                    continue  # The reused signed histories run in test_signed_domains.
                entry = row['entry']
                with self.subTest(entry=entry):
                    graph = request('emit-core-export', path=HERE / row['source'], entry=entry, outputDir=tmp)
                    path.write_text(graph['core'])
                    keys = ('value', 'counter', 'ready')
                    arg = dict(zip(keys, row['semantic_inputs'], strict=True))
                    want = dict(zip(keys, row['expected']['semantic_leaves'], strict=True))
                    reply = request('run', path=path, entry=entry, inputs=[arg])
                    self.assertEqual(reply['observation'], {'status': 'ok', 'result': want})

                    fn, = workers(tmp, path, entry)
                    fn.restype = c.c_bool
                    before = Snapshot(Mixed(*map(int, row['physical_inputs'])), 1)
                    after = Snapshot()
                    self.assertTrue(fn(c.byref(before), c.byref(after)))
                    self.assertEqual(after.ready, 1)
                    actual = [c.c_uint64(after.value.value).value, after.value.counter, after.value.ready]
                    self.assertEqual(actual, list(map(int, row['expected']['physical_words'])))


if __name__ == '__main__':
    unittest.main()
