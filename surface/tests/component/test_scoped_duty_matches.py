"""Pure scalar sites preserve admitted keep/replace duty state."""
import hashlib
import json
from pathlib import Path
import tempfile
import unittest

from surface.tests.native import Diagnostic, export, load
from surface.tests.component import test_unchanged_scalar_match as previous

ROOT = Path(__file__).resolve().parents[3]
PACKET = ROOT / 'surface/tests/resources/scoped-duty-matches'
CASES = json.loads((PACKET / 'CASES.json').read_text())
FENCES = json.loads((PACKET / 'FENCES.json').read_text())


class ScopedDutyMatches(unittest.TestCase):
    core_admits = previous.UnchangedScalarMatch.core_admits
    provider = previous.UnchangedScalarMatch.provider

    def test_controls_and_candidates_keep_exact_entry_APIs_and_Core(self):
        with tempfile.TemporaryDirectory() as directory:
            directory = Path(directory)
            library = self.provider(ROOT / CASES['provider'], directory)
            for treatment, filename in CASES['treatments'].items():
                checked = load(PACKET / filename, library)
                for entry in ('run_keep', 'run_replace'):
                    literal = CASES['api_literal']
                    api = {**literal, 'functions': {entry: literal['functions'][entry]}}
                    fingerprint = hashlib.sha256(json.dumps(
                        api, sort_keys=True, separators=(',', ':')).encode()).hexdigest()
                    with self.subTest(treatment=treatment, entry=entry):
                        self.assertEqual(checked.api(entry), dict(api, fingerprint=fingerprint))
                        for mode in ('inline', 'shared'):
                            core, mapping = export(checked, entry, calls=mode)
                            self.assertTrue(mapping)
                            path = directory / f'{treatment}-{entry}-{mode}.vive'
                            path.write_text(core)
                            self.core_admits(path)

    def test_marked_owners_preserve_independent_policies(self):
        with tempfile.TemporaryDirectory() as directory:
            directory = Path(directory)
            library = self.provider(ROOT / FENCES['provider'], directory)
            load(PACKET / FENCES['control'], library)
            for row in FENCES['profile_cases']:
                source = (PACKET / row['base']).read_text()
                for edit in row['edits']:
                    self.assertEqual(source.count(edit['old']), edit['count'])
                    source = source.replace(edit['old'], edit['new'],
                                            edit.get('replacements', edit['count']))
                source += row.get('append', '')
                with self.subTest(case=row['id']):
                    path = directory / (row['id'] + '.vive')
                    if row['id'] in {'mixed-policy-in-one-function', 'nested-expression-propagation'}:
                        load(path, library, source=source)
                        continue
                    with self.assertRaises(Diagnostic) as caught:
                        load(path, library, source=source)
                    code = 'S_RESOURCE' if row['id'] == 'public-scoped-resource' else row['expected_code']
                    self.assertEqual(caught.exception.code, code)
                    self.assertNotEqual(caught.exception.code, 'S_SYNTAX')


if __name__ == '__main__':
    unittest.main()
