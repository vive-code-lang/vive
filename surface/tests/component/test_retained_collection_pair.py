"""Real checked vector frames retain two distinct Source-owned collections."""
import json
from pathlib import Path
import tempfile
import unittest

from surface.tests.native import Diagnostic, export, load
from surface.tests.component import test_unchanged_scalar_match as previous

ROOT = Path(__file__).resolve().parents[3]
PACKET = ROOT / 'surface/tests/collections/retained-pair'


def edited(base, edits):
    for edit in edits:
        if base.count(edit['old']) != edit['count']:
            raise AssertionError('frozen edit occurrence count differs')
        base = base.replace(edit['old'], edit['new'])
    return base


class RetainedCollectionPair(unittest.TestCase):
    provider = previous.UnchangedScalarMatch.provider
    core_admits = previous.UnchangedScalarMatch.core_admits

    def admit_core(self, checked, directory, label):
        for mode in ('inline', 'shared'):
            core, mapping = export(checked, 'run', calls=mode)
            self.assertTrue(mapping)
            target = directory / (label + '-' + mode + '.vive')
            target.write_text(core)
            self.core_admits(target)

    def test_statement_and_direct_calls_preserve_selected_API_and_Core(self):
        with tempfile.TemporaryDirectory() as temporary:
            directory = Path(temporary)
            provider = self.provider(ROOT / 'core/std/vector_transfer.vive', directory)
            control = load(PACKET / 'control.vive', provider)
            candidate = load(PACKET / 'candidate.vive', provider)
            api = control.api('run')
            self.assertEqual(api['functions']['run']['parameters'],
                [['n', 'Count'], ['m', 'Count'], ['spare', 'Count'], ['guard', 'Bool']])
            self.assertEqual(candidate.api('run'), api)
            self.admit_core(control, directory, 'control')
            self.admit_core(candidate, directory, 'candidate')

    def test_actual_alias_modes_nominals_and_exact_formal_mapping(self):
        fences = json.loads((PACKET / 'FENCES.json').read_text())
        base = (PACKET / fences['base']).read_text()
        with tempfile.TemporaryDirectory() as temporary:
            directory = Path(temporary)
            provider = self.provider(ROOT / 'core/std/vector_transfer.vive', directory)
            for row in fences['refusals']:
                with self.subTest(case=row['id']):
                    path = directory / (row['id'] + '.vive')
                    load(path, provider, source=edited(base, row['control_edits']))
                    with self.assertRaises(Diagnostic) as caught:
                        load(path, provider, source=edited(base, row['candidate_edits']))
                    local_errors = {'nonedit-owner-input': 'S_LIBRARY', 'third-owner-input': 'S_LIBRARY',
                                    'public-owner-prototype': 'S_VISIBILITY'}
                    self.assertEqual(caught.exception.code, local_errors.get(row['id'], row['expected_code']))
                    if row['id'] == 'duplicate-actual':
                        self.assertIn('must be distinct', caught.exception.message)
            for row in fences['positive_controls']:
                path = directory / (row['id'] + '.vive')
                checked = load(path, provider, source=edited(base, row['edits']))
                self.admit_core(checked, directory, row['id'])


if __name__ == '__main__':
    unittest.main()
