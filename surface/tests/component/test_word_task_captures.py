"""Words use checked nested views, never the incoming Bytes duplication rule."""
import json
from pathlib import Path
import unittest

from surface.tests.native import Diagnostic, check, export
from surface.tests.task_dispatch import dispatch_arms

PACKET = Path(__file__).resolve().parents[1] / 'concurrency/word-captures'


class WordTaskCaptures(unittest.TestCase):
    def setUp(self):
        self.source = (PACKET / 'source.vive').read_text()

    def checked(self, source=None):
        return check(self.source if source is None else source,
                       source_profile='readonly-bytes')

    def test_both_call_modes_use_distinct_incoming_spans_and_status_gate(self):
        model = self.checked()
        for calls in ('inline', 'shared'):
            core, _ = export(model, 'run', calls=calls)
            self.assertEqual(core.count('  span.open '), 2)
            arms = dispatch_arms(core)
            self.assertEqual((arms[0][1], arms[1][1]), ('left', 'right'))
            self.assertNotEqual(arms[0][2], arms[1][2])
            for status in range(5):
                self.assertIn(f'set status {status}', core)
            self.assertTrue(any('left:span right:span' in h for h in core.splitlines()))

    def test_frozen_access_and_effect_refusals(self):
        for case in json.loads((PACKET/'CASES.json').read_text())['static_controls']:
            source = self.source.replace(case['old'], case['new']) + case.get('append', '')
            with self.subTest(case=case['id']), self.assertRaises(Diagnostic):
                self.checked(source)

    def test_both_computations_must_lend_the_same_incoming_root(self):
        source = self.source.replace('foreground := read(input,n);', 'foreground := scalar(n);')
        source += '\nscalar(n:Index)->Value { return Value(n); }'
        with self.assertRaises(Diagnostic) as caught:
            self.checked(source)
        self.assertEqual(caught.exception.code, 'S_UNSUPPORTED')

    def test_numeric_domain_named_words_stays_scalar(self):
        source = '''module shadow; pub domain Words=0..63; pub domain Launch=0..0;
left(x:Words)->Words { return x; }
pub run(n:Words,m:Words)->Result[Words,Launch] !{spawn} {
 scope jobs {
  child := (spawn jobs { return left(m); })?;
  foreground := left(n); background := await child;
  return Ok(foreground+background);
 }
}'''
        core, _ = export(self.checked(source), 'run', calls='shared')
        self.assertNotIn(':span', core)
        self.assertNotIn('span.open', core)

    def test_length_and_literal_index_keep_explicit_domain_projection(self):
        for expression in ('Value(input.len)', 'Value(input[0])'):
            self.checked(self.source.replace('Value(input[index])', expression))

