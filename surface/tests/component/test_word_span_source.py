"""Borrowed spans preserve their element types and access across lexical scopes."""
import unittest

from surface.tools.native_frontend import Diagnostic, request


class WordSpanSource(unittest.TestCase):
    def test_distinct_byte_and_word_inputs_remain_distinct_across_helpers(self):
        source = '''domain Words = 0..=9
fn flag(input:Words):word => word(input)
fn select(left:span, tag:bytes, right:span):word
  return left[0] + word(tag[0]) * 10 + right[0] * 100
pub fn read(input:span, data:bytes, other:span):word
  return select(other[1..], data, input[..1])? + flag(1)?
'''
        row = request('run', path='<source>', entry='read', source=source,
                      inputs=['span:3', 'hex:07', 'span:99,2'])
        self.assertEqual(row['observation'], {'status': 'ok', 'result': 373})

    def test_borrow_cannot_grant_write_access_or_escape_as_owned_storage(self):
        for source, error in [
            ('pub fn write(xs:span):word\n  xs[0] = 7\n  return xs[0]', 'mutable'),
            ('pub fn read(xs:span):word => word(xs)', 'integer'),
            ('pub fn consume(take xs:span):word => xs[0]', 'remain live'),
            ('pub fn escape(xs:span):span => xs', 'remain live'),
        ]:
            with self.subTest(source=source), self.assertRaisesRegex(Diagnostic, error):
                request('check', path='<source>', source=source + '\n')
