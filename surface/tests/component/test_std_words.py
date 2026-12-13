"""Word queries keep their nominal result across standard imports."""
from pathlib import Path
import unittest

from surface.tests.native import Diagnostic, request

SOURCE = Path(__file__).resolve().parents[1] / 'stdlib/words/client.vive'


class StandardWords(unittest.TestCase):
    def test_find_returns_the_imported_option(self):
        source = """import std.words
import std.option (Option)
pub fn find(data:span, key:word):Option<word> => words.find(data,key)?
"""
        for key, expected in [(3, dict(tag='Some', payload=[1])), (5, dict(tag='None', payload=[]))]:
            call = request('run', path=SOURCE, source=source, entry='find', inputs=['span:6,3,3', key])
            self.assertEqual(call['observation']['result'], expected)

    def test_equal_bounds_still_require_a_conversion(self):
        source = """import std.words
pub domain Key = 0..=18446744073709551615
pub fn count(data:span, key:Key):word => words.count(data,key)?
"""
        with self.assertRaisesRegex(Diagnostic, 'expected word, found Key'):
            request('check', path=SOURCE, source=source)
        call = request('run', path=SOURCE, source=source.replace('data,key)', 'data,word(key))'),
                       entry='count', inputs=['span:6,3,3', 3])
        self.assertEqual(call['observation']['result'], 2)


if __name__ == '__main__':
    unittest.main()
