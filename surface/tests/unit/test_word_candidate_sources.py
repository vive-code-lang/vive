"""Keep public module contracts explicit without rewriting behavior answers."""
from importlib import import_module
import json
from pathlib import Path
from unittest.mock import patch
import unittest

sources = import_module('surface.tests.libraries.multi-output.admission.candidate_sources')
HERE = Path(__file__).resolve().parents[1] / 'libraries/multi-output/admission'


class WordCandidateSources(unittest.TestCase):
    def test_public_source_correction_preserves_every_other_frozen_field(self):
        original = json.loads((HERE / 'candidate.json').read_text())
        revised = sources.read()
        self.assertEqual(revised.pop('source_profile'), 'explicit-public-contracts-v1')
        self.assertEqual(revised.pop('source_profile_base'), 'fb5e040c')
        self.assertEqual(revised.pop('source_comment_profile'), 'surface-comment-spelling-v1')
        self.assertEqual(revised.pop('source_diagnostic_profile'), 'existing-outcome-shape-diagnostic-v1')
        case = next(c for c in revised['cases'] if c['id'] == 'root-restored-mtime')
        self.assertEqual(case['text'], '\n// same-interface external edit\n')
        case['text'] = '\n# same-interface external edit\n'
        case = next(c for c in revised['cases'] if c['id'] == 'wrong-return-type')
        self.assertEqual(case['expected'], 'S_RESULT')
        case['expected'] = 'S_TYPE'
        for text in revised.pop('sources').values():
            self.assertIn('pub domain N=0..9;', text)
            self.assertIn('pub sum Reply {', text)
        original.pop('sources')
        self.assertEqual(revised, original)

    def test_source_body_change_cannot_hide_in_the_visibility_correction(self):
        original_read = Path.read_text

        def corrupted(path, *args, **kwargs):
            text = original_read(path, *args, **kwargs)
            if path.name == 'candidate-public.json':
                return text.replace('return deliver(n);', 'return Ok(n,7);')
            return text

        with patch.object(Path, 'read_text', corrupted), self.assertRaises(AssertionError):
            sources.read()


if __name__ == '__main__':
    unittest.main()
