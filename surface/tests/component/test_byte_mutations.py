"""Each deliberate AV1 mistake changes the original independent observation."""
import json
import unittest

from surface.tests.fixtures.providers import BYTE_HERE as HERE
from surface.tests.native import request

SOURCE = HERE / 'typed.vive'
# Use the original word transport to expose invalid tags and discarded fields.
EXPORTS = """
pub fn observe_window(input:bytes, first last:Index) -> tag span payload kind:word
  match window(..)?
    Ok(n, size, k) => return 1, word(n), word(size), word(k)
    Err => return ..0

pub fn observe_ignore(input:bytes) -> tag size:word
  match ignore(..)?
    Ok(n) => return 0, word(n)
    Err(e) => return 1, word(e)
"""
EDITS = {
    'span-and-payload-swapped': ('1, word(n), word(size)', '1, word(size), word(n)'),
    'refusal-tagged-as-success': ('Err => return ..0', 'Err => return 1, 0, 0, 0'),
    'whole-parent-instead-of-window': ('header(input[first..last])?', 'header(input)?'),
    'missing-inverted-bound': ('=> header(input[first..last])?',
                               '\n  if first > last return Header.Err()\n  return header(input[first..last])?'),
    'payload-containment-added': ('    return Header.Ok(', '    guard span <= input.len\n    return Header.Ok('),
    'ignored-selected-field-guard-removed': ('Kind(kind)?', 'Kind(0)?'),
}


class ByteMutations(unittest.TestCase):
    def test_six_admitted_mutations_change_the_expected_words(self):
        windows = json.loads((HERE / 'header-cases.json').read_text())['windows']
        for row in json.loads((HERE / 'mutations.json').read_text())['cases']:
            with self.subTest(mutation=row['id']):
                source = SOURCE.read_text()
                if row['provider'] == 'real':
                    case = next(w for w in windows if w['id'] == row['case'])
                    inputs = ['hex:' + case['hex'], case['first'], case['end']]
                    intended = dict(ok='words' in case, words=case.get('words', []))
                else:
                    source = source.partition('fn av1_sized_obu_header')[0]
                    source += (HERE / 'invalid-kind.vive').read_text()
                    inputs, intended = ['hex:' + row['hex']], row['intended']
                source += EXPORTS
                before, after = EDITS[row['id']]
                self.assertEqual(source.count(before), 1)
                for body, expected in [(source, intended), (source.replace(before, after), row['wrong'])]:
                    reply = request('run', path=SOURCE, source=body, inputs=inputs, entry='observe_' + row['entry'])
                    observation = dict(status='ok' if expected['ok'] else 'err',
                                       result=expected['words'] if expected['ok'] else None)
                    self.assertEqual(reply['observation'], observation)


if __name__ == '__main__':
    unittest.main()
