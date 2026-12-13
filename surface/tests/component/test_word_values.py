"""Read only the selected words and narrow them independently of the index."""
import unittest

from surface.tests.word_windows import cases, replay
from surface.tools.native_frontend import Diagnostic, request


class WordValues(unittest.TestCase):
    def test_selected_width_and_relative_index(self):
        replay(self, 'values/index.vive', cases('values')['normal'])

    def test_index_and_extent_are_wider_than_the_result(self):
        source = '''pub fn bounded(xs:span, i:word):u8
  if i >= xs.len return 0
  return u8(xs[i])
'''
        span = 'span:' + '256,' * 300 + '7'
        for index, value in [(300, 7), (301, 0)]:
            row = request('run', path='<source>', entry='bounded', source=source, inputs=[span, index])
            self.assertEqual(row['observation'], {'status': 'ok', 'result': value})

    def test_scalar_len_field_is_not_a_descriptor(self):
        source = '''record Packet len:u8 derive copy forget
pub fn read(xs:span):u8
  p := Packet(u8(xs[0]))
  return p.len
'''
        row = request('run', path='<source>', entry='read', source=source, inputs=['span:5,6'])
        self.assertEqual(row['observation'], {'status': 'ok', 'result': 5})
        with self.assertRaisesRegex(Diagnostic, 'view'):
            request('check', path='<source>', source=source.replace('p.len', 'p[0]'))
