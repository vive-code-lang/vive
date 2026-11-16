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
                        run = subprocess.run(
                            [HERE.parents[3] / 'core/.lake/build/bin/nativeC', 'reference',
                             path, 'handoff_run', *map(str, case['input_words'])],
                            capture_output=True, text=True)
                        self.assertEqual(run.returncode, 0, run.stderr)
                        words = case['expected']['physical_words']
                        self.assertEqual(json.loads(run.stdout), {
                            'status': 'ok' if words else 'err', 'result': words[0] if words else None})
        self.assertTrue(mapping)
        self.assertTrue(all(1 <= row['core_line'] <= len(core.splitlines()) for row in mapping))
        self.assertEqual(export(checked, 'run', calls='shared', export_name='handoff_run'), shared)
        self.assertEqual(checked.api('run'), before)
        self.assertEqual(list(before['functions']), ['run'])

    def test_fold_budget_falls_back_to_full_shared_frames(self):
        source = (HERE / 'source.vive').read_text()
        # leaf and f0 separately fit. Moving leaf into f0 exceeds its slot budget.
        for name in ('leaf', 'f0'):
            header = name + '(x:N) -> N {'
            locals_ = ''.join(f' saved{i}:N := x + {i + 1};' for i in range(132))
            source = source.replace(header, header + locals_, 1)
        checked = check(source)
        full = export(checked, 'run', calls='shared', export_name='handoff_run')
        core, mapping, decision = auto_export(checked, 'run', export_name='handoff_run')
        self.assertEqual((core, mapping), full)
        self.assertEqual(decision, self.packet['call_selection'])

    def test_invalid_export_name_propagates_from_auto_and_explicit_strategies(self):
        checked = load(HERE / 'source.vive')
        for mode in ('inline', 'shared', 'auto'):
            with self.subTest(mode=mode), self.assertRaisesRegex(RuntimeError, 'ASCII identifier'):
                export(checked, 'run', calls=mode, export_name='not.a.symbol')


if __name__ == '__main__':
    unittest.main()
