"""Post-implementation informed auto/shared integration over frozen Source and expected words."""
import json
from pathlib import Path
import re
import subprocess
import tempfile
import unittest

from surface.tests.native import auto_export, check, export, load

HERE = Path(__file__).resolve().parents[1] / 'build/scaling-handoff'


class ScalingHandoff(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.packet = json.loads((HERE / 'CASES.json').read_text())

    def check_result(self, path, inputs, result):
        run = subprocess.run(
            [HERE.parents[3] / 'core/.lake/build/bin/nativeC', 'reference',
             path, 'handoff_run', *map(str, inputs)], capture_output=True, text=True)
        self.assertEqual(run.returncode, 0, run.stderr)
        self.assertEqual(json.loads(run.stdout), {
            'status': 'err' if result is None else 'ok', 'result': result})

    def test_informed_manual_literals_stay_separate_from_emission(self):
        self.assertIn('Post-implementation informed', self.packet['classification'])
        self.assertEqual([(row['input_words'], row['expected'])
                          for row in self.packet['cases']], [
            ([7], dict(status='ok', physical_words=[135])),
            ([250], dict(status='trap', physical_words=[]))])
        # No interpreter or compiler generates these expected values.

    def test_auto_folds_only_leaf_and_preserves_explicit_shared_and_api(self):
        checked = load(HERE / 'source.vive')
        before = json.loads(json.dumps(checked.api('run')))
        shared = export(checked, 'run', calls='shared', export_name='handoff_run')
        core, mapping, decision = auto_export(checked, 'run', export_name='handoff_run')
        self.assertEqual(decision, self.packet['call_selection'])
        # Walk the repeated call chain from its public root. Only f0's final
        # call to leaf disappears; its addition moves into f0's own frame.
        def call_chain(text):
            bodies = dict(re.findall(r'^(?:private )?proc (\w+) [^\n]+\n(.*?)^end$',
                                     text, re.M | re.S))
            name = 'handoff_run'
            chain = []
            while True:
                body = bodies.pop(name)
                calls = re.findall(r'^ +call (\w+) ', body, re.M)
                chain.append(len(calls))
                if not calls:
                    self.assertIn('add ', body)
                    break
                self.assertEqual(len(set(calls)), 1)
                name = calls[0]
            self.assertFalse(bodies)
            return chain
        self.assertEqual(call_chain(shared[0]), [1] + [2] * 7 + [1, 0])
        self.assertEqual(call_chain(core), [1] + [2] * 7 + [0])
        for mode, text in [('shared', shared[0]), ('auto', core)]:
            with tempfile.TemporaryDirectory() as directory:
                path = Path(directory) / 'program.vive'
                path.write_text(text)
                for case in self.packet['cases']:
                    with self.subTest(mode=mode, case=case['id']):
                        words = case['expected']['physical_words']
                        self.check_result(path, case['input_words'], words[0] if words else None)
        self.assertTrue(mapping)
        self.assertTrue(all(1 <= row['core_line'] <= len(core.splitlines()) for row in mapping))
        self.assertEqual(export(checked, 'run', calls='shared', export_name='handoff_run'), shared)
        self.assertEqual(checked.api('run'), before)
        self.assertEqual(list(before['functions']), ['run'])

    def test_folding_large_frames_preserves_local_values_and_domain_checks(self):
        source = (HERE / 'source.vive').read_text()
        locals_ = ''.join(f' saved{i}:N := x + {i + 1};' for i in range(132))
        source = source.replace('return x+1;', locals_ + ' return saved131 - 131;')
        source = source.replace('return leaf(x);', locals_ + ' return leaf(saved131 - 132);')
        checked = check(source)
        shared, _ = export(checked, 'run', calls='shared', export_name='handoff_run')
        folded, _, _ = auto_export(checked, 'run', export_name='handoff_run')
        self.assertLess(folded.count('private proc '), shared.count('private proc '))
        # Both frames use the same local names. At x=123 the last fits in N
        # and run adds 128. At 124 that local overflows, even though 252 fits.
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'folded.vive'
            path.write_text(folded)
            self.check_result(path, [123], 251)
            self.check_result(path, [124], None)

    def test_invalid_export_name_propagates_from_auto_and_explicit_strategies(self):
        checked = load(HERE / 'source.vive')
        for mode in ('inline', 'shared', 'auto'):
            with self.subTest(mode=mode), self.assertRaisesRegex(RuntimeError, 'ASCII identifier'):
                export(checked, 'run', calls=mode, export_name='not.a.symbol')


if __name__ == '__main__':
    unittest.main()
