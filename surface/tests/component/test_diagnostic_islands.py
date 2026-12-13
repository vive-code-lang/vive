"""Replay independent failures and a caller on fresh typed source overlays."""
import unittest

from surface.tests.native import Diagnostic, request


SOURCE = """pub domain Count = 0..=9
pub domain Index = 0..=9
pub fn consume(n:Count):Count => absent
pub fn caller(n:Count):Count => consume(n)?
pub fn wrong(n:Index, fallback:Count):Count => n
pub fn healthy(n:Count):Count => n
"""


def query(op, source):
    return request(op, path='dependent.vive', source=source)


def check(source, *selected):
    if selected:
        lines = source.splitlines(keepends=True)
        for fn in query('authoring-parse', source)['functions']:
            if fn['name']['text'] not in selected:
                lines[fn['name']['line'] - 1] = '\n'
        source = ''.join(lines)
    try:
        return query('check', source)['core_admission']
    except Diagnostic as error:
        return error.code, error.token.line, error.token.column


class DiagnosticIslands(unittest.TestCase):
    def test_repairs_in_either_order_preserve_the_other_error_and_all_headers(self):
        leaf, mismatch = ('S_NAME', 3, 34), ('S_TYPE', 5, 48)
        self.assertEqual(check(SOURCE), leaf)
        self.assertEqual(check(SOURCE, 'consume', 'caller'), leaf)
        self.assertEqual(check(SOURCE, 'wrong'), mismatch)
        self.assertEqual(check(SOURCE, 'healthy'), 'checked')

        fixed_leaf = SOURCE.replace('absent', 'n')
        fixed_type = SOURCE.replace('fallback:Count):Count => n', 'fallback:Count):Count => fallback')
        self.assertEqual(check(fixed_leaf), mismatch)
        self.assertEqual(check(fixed_leaf, 'consume', 'caller'), 'checked')
        bad_call = fixed_leaf.replace('consume(n)?', 'consume(f)?')
        self.assertEqual(check(bad_call, 'consume', 'caller'), ('S_NAME', 4, 41))
        self.assertEqual(check(fixed_type), leaf)

        repaired = fixed_type.replace('absent', 'n')
        self.assertEqual(check(repaired), 'checked')
        headers = query('signature', repaired)
        self.assertEqual(query('signature', SOURCE), headers)
        self.assertEqual(query('signature', bad_call), headers)
        self.assertEqual(check(SOURCE), leaf)
