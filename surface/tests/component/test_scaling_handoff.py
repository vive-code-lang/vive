"""Intermediate domain checks survive repeated calls and wide local frames."""
import json
from pathlib import Path
import tempfile
import unittest

from surface.tests.numeric.exports import check_exports, workers
from surface.tools.native_frontend import request

HERE = Path(__file__).resolve().parents[1] / 'build/scaling-handoff'
SOURCE = HERE / 'source.vive'


class ScalingHandoff(unittest.TestCase):
    def replay(self, source, cases):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / 'graph.vive'
            graph = request('emit-core-export', path=SOURCE, source=source,
                            entry='run', exportName='handoff_run', outputDir=tmp)
            path.write_text(graph['core'])
            lib = workers(Path(tmp), path, ['handoff_run'])
            for inputs, words in cases:
                with self.subTest(inputs=inputs):
                    result = request('run', path=path, entry='handoff_run', inputs=inputs)
                    want = {'status': 'ok', 'result': words[0]} if words else {'status': 'trap'}
                    self.assertEqual(result['observation'], want)
                    check_exports(self, lib, 'handoff_run', inputs, words)

    def test_informed_addition_and_overflow_cases(self):
        cases = json.loads((HERE / 'CASES.json').read_text())['cases']
        self.replay(SOURCE.read_text(), [(c['input_words'], c['expected']['physical_words'])
                                         for c in cases])

    def test_wide_frames_preserve_local_domain_checks(self):
        locals_ = ''.join(f'  saved{i}:N := x + {i + 1}\n' for i in range(132))
        source = SOURCE.read_text().replace(' => x + 1\n', '\n' + locals_ + '  return saved131 - 131\n')
        source = source.replace(' => leaf(x)?\n', '\n' + locals_ + '  return leaf(saved131 - 132)?\n')
        # At 124, saved131 overflows even though the final 252 would fit.
        self.replay(source, [([123], [251]), ([124], [])])

    def test_invalid_export_name(self):
        with self.assertRaisesRegex(RuntimeError, 'ASCII identifier'):
            request('emit-core-export', path=SOURCE, entry='run', exportName='invalid.name')


if __name__ == '__main__':
    unittest.main()
