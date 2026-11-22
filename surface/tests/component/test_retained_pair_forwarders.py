"""Checked pair aliases preserve exact formal identity and opaque library use."""
import json
import hashlib
from pathlib import Path
import shutil
import tempfile
import unittest

from surface.tests.native import Diagnostic, export, load
from surface.tests.component import test_unchanged_scalar_match as previous

ROOT = Path(__file__).resolve().parents[3]
PACKET = ROOT / 'surface/tests/collections/retained-forwarders'


def edited_tree(source, target, edits):
    shutil.copytree(source, target)
    for edit in edits:
        path = target / edit['file']
        text = path.read_text()
        if text.count(edit['old']) != edit['count']:
            raise AssertionError('frozen edit occurrence count differs')
        path.write_text(text.replace(edit['old'], edit['new']))
    return target / 'entry.vive'


class RetainedPairForwarders(unittest.TestCase):
    provider = previous.UnchangedScalarMatch.provider
    core_admits = previous.UnchangedScalarMatch.core_admits

    def test_all_three_treatments_keep_selected_API_and_checked_Core(self):
        with tempfile.TemporaryDirectory() as temporary:
            directory = Path(temporary)
            provider = self.provider(ROOT / 'core/std/vector_transfer.vive', directory)
            expected = None
            for name in ('control', 'wrapper', 'alias'):
                checked = load(PACKET / name / 'entry.vive', provider)
                api = checked.api('run')
                if expected is None:
                    expected = api
                    self.assertEqual(api['functions']['run']['parameters'],
                        [['n', 'retained_pair_forwarders.Count'],
                         ['m', 'retained_pair_forwarders.Count'],
                         ['spare', 'retained_pair_forwarders.Count'], ['guard', 'Bool']])
                self.assertEqual(api, expected)
                for mode in ('inline', 'shared'):
                    core, mapping = export(checked, 'run', calls=mode)
                    self.assertTrue(mapping)
                    target = directory / (name + '-' + mode + '.vive')
                    target.write_text(core)
                    self.core_admits(target)

    def test_exact_forwarding_identity_and_existing_refusals(self):
        fences = json.loads((PACKET / 'FENCES.json').read_text())
        with tempfile.TemporaryDirectory() as temporary:
            directory = Path(temporary)
            provider = self.provider(ROOT / 'core/std/vector_transfer.vive', directory)
            for row in fences['refusals']:
                with self.subTest(case=row['id']):
                    base = PACKET / row['base']
                    control = edited_tree(base, directory / (row['id'] + '-control'), row['control_edits'])
                    candidate = edited_tree(base, directory / (row['id'] + '-candidate'), row['candidate_edits'])
                    load(control, provider)
                    if row['id'] in {'declared-effectful-wrapper', 'unseeded-wrapper-cycle'}:
                        load(candidate, provider)
                        continue
                    with self.assertRaises(Diagnostic) as caught:
                        load(candidate, provider)
                    if row['id'] == 'extra-wrapper-body-statement':
                        adoption = json.loads((PACKET / 'FENCE-ADOPTION.json').read_text())
                        self.assertEqual(adoption['exact_original_row'], row)
                        self.assertEqual(adoption['original_expected_codes_preserved'], row['expected_codes'])
                        self.assertEqual(adoption['original_sha256'], hashlib.sha256((PACKET / 'FENCES.json').read_bytes()).hexdigest())
                        self.assertEqual(caught.exception.code, adoption['original_observed_code'])
                        row = adoption['replacement_row']
                        corrected = edited_tree(base, directory / 'extra-wrapper-typed-candidate', row['candidate_edits'])
                        load(corrected, provider)
                        continue
                    self.assertIn(caught.exception.code, row['expected_codes'])
                    if row['id'] == 'duplicate-caller-actual':
                        self.assertIn('must be distinct', caught.exception.message)
                    if row['id'] == 'duplicate-wrapper-formal':
                        self.assertIn('must be distinct', caught.exception.message)

    def test_public_source_wrapper_does_not_become_a_native_owner_entry(self):
        with tempfile.TemporaryDirectory() as temporary:
            directory = Path(temporary)
            provider = self.provider(ROOT / 'core/std/vector_transfer.vive', directory)
            checked = load(PACKET / 'wrapper/bag.vive', provider)
            self.assertIn('append', checked.api()['functions'])
            with self.assertRaises(Diagnostic) as caught:
                export(checked, 'append')
            self.assertEqual(caught.exception.code, 'S_ENTRY')


if __name__ == '__main__':
    unittest.main()
