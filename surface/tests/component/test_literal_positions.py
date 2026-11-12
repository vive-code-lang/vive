"""Contextual endpoints preserve numeric contracts and the raw byte control."""
import json
from pathlib import Path
import unittest

from surface.compiler.core_calls import CoreLibrary
from surface.compiler.frontend import Checked, Diagnostic, Emitter
from surface.compiler.profiles import SourceProfile
from surface.tests.component.test_byte_source_profile import interface

HERE = Path(__file__).resolve().parents[1] / 'libraries/borrowed-bytes/syntax'


def checked(source, normal=True):
    library = CoreLibrary(HERE.parent / 'window-outcomes/provider.vive', interface(),
        experimental_word_outcomes=True, source_byte_bindings=normal,
        experimental_byte_views=not normal)
    return Checked(source, library, source_profile=(SourceProfile.READONLY_BYTES
                                                   if normal else SourceProfile.CONTROL))


class LiteralPositions(unittest.TestCase):
    def corpus(self, normal):
        corpus = json.loads((HERE / 'literal-positions.json').read_text())
        corrections = json.loads((HERE / 'position-corrections.json').read_text())['corrections']
        phase = 'candidate' if normal else 'baseline'
        for case in corpus['cases']:
            expected = dict(case[phase])
            for correction in corrections:
                if correction['case'] == case['id']:
                    self.assertEqual(expected['code'], correction['old_code'])
                    expected['code'] = correction['new_code']
            if normal:
                adoption = json.loads((HERE.parent/'helpers/adoption.json').read_text())
                for row in adoption['superseded_refusals']:
                    if row['corpus'].endswith('syntax/literal-positions.json') and row['case'] == case['id']:
                        self.assertEqual(expected, row['historical'])
                        expected = row['normal']
            if case['id'] == 'no-global-wide-integer':
                # Full-word numeric admission changes the global literal budget,
                # while this original N=0..9 Source still rejects its value.
                self.assertEqual(expected, dict(status='rejected', code='S_UNSUPPORTED'))
                expected = dict(status='rejected', code='S_CONSTANT')
            with self.subTest(case=case['id'], phase=phase):
                if expected['status'] == 'checked':
                    result = checked(case['source'], normal)
                    self.assertTrue(Emitter(result).program_export(case['entry'])[0])
                else:
                    with self.assertRaises(Diagnostic) as error:
                        checked(case['source'], normal)
                    self.assertEqual(error.exception.code, expected['code'])

    def test_normal_candidate_corpus_retains_exact_refusals(self):
        self.corpus(True)

    def test_raw_internal_corpus_retains_the_historical_rules(self):
        self.corpus(False)

    def test_position_literals_do_not_publish_a_numeric_default(self):
        source = next(c['source'] for c in json.loads((HERE / 'literal-positions.json').read_text())['cases']
                      if c['id'] == 'word-last-empty')
        self.assertEqual(checked(source).api('run')['domains'], {'N': [0, 9]})

    def test_nonliteral_endpoints_preserve_identical_lowering(self):
        source = next(c['source'] for c in json.loads((HERE / 'literal-positions.json').read_text())['cases']
                      if c['id'] == 'typed-separate-domains')
        self.assertEqual(Emitter(checked(source)).program_export('run'),
                         Emitter(checked(source, False)).program_export('run'))

    def test_superseded_normal_fixture_keeps_its_raw_refusal(self):
        source = next(c['source'] for c in json.loads((HERE.parent / 'admission/candidate.json').read_text())['rejected']
                      if c['id'] == 'untyped-window-bounds')
        self.assertTrue(Emitter(checked(source)).program_export('run')[0])
        with self.assertRaises(Diagnostic) as error:
            checked(source, False)
        self.assertEqual(error.exception.code, 'S_VIEW')


if __name__ == '__main__':
    unittest.main()
