"""Replay the six independent call histories through checked exports."""
import json
from pathlib import Path
import tempfile
import unittest

from surface.tools.export_groups import prepare
from surface.tools.native_frontend import request

HERE = Path(__file__).resolve().parents[1] / 'build/call-planning'


class CallPlanning(unittest.TestCase):
    def test_repeated_calls_order_and_failure_across_exports(self):
        cases = json.loads((HERE / 'CASES.json').read_text())['cases']
        names = [case['entry'] for case in cases]
        for bundle in (False, True):
            with tempfile.TemporaryDirectory() as directory:
                out = Path(directory)
                plan = prepare(HERE / 'source.vive', names, bundle=bundle, output_dir=out)
                for name, text in plan['files'].items():
                    (out / name).write_text(text)
                exports = plan['manifest']['entries']
                self.assertEqual([e['entry'] for e in exports], names)
                for case, row in zip(cases, exports):
                    with self.subTest(bundle=bundle, entry=case['entry']):
                        expected = case['expected']
                        reply = request('run', path=out / row['core'], entry=row['core_entry'],
                                        inputs=case['semantic_inputs'])['observation']
                        self.assertEqual(reply['status'], expected['status'])
                        self.assertEqual(reply.get('result'), expected['semantic_value'])

    def test_recursive_helper_keeps_its_return_continuation(self):
        source = """pub fn run(n:word):word
  if n == 0
    return n
  return step(n - 1)? + 1
fn step(n:word):word => run(n)?
"""
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'count.vive'
            path.write_text(source)
            exported = request('emit-core-export', path=path, entry='run', outputDir=directory)
            target = path.with_name('export.vive')
            target.write_text(exported['core'])
            reply = request('run', path=target, entry=exported['core_entry'], inputs=[21])
            self.assertEqual(reply['observation'], {'status': 'ok', 'result': 21})


if __name__ == '__main__':
    unittest.main()
