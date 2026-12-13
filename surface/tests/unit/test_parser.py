"""Expression grouping and diagnostic locations through the typed frontend."""
import unittest

from surface.tests.native import Diagnostic, parse


class Parser(unittest.TestCase):
    def test_parentheses_override_multiplication_precedence(self):
        for expression, first, last in [('a + b * c', 'mul', 'add'), ('(a + b) * c', 'add', 'mul')]:
            with self.subTest(expression=expression):
                source = f'module t\npub fn f(a b c:word):word => {expression}'
                worker, = parse(source)['declarations']
                inner, outer = [row for row in worker['body'] if row[0] in ('add', 'mul')]
                self.assertEqual((inner[0], outer[0]), (first, last))
                self.assertIn(inner[1], outer[2:])

    def test_unfinished_wide_signature_reports_the_end_of_input(self):
        header = 'pub fn f(' + ','.join(f'p{i}:word' for i in range(16384))
        with self.assertRaises(Diagnostic) as caught:
            parse('module t\n' + header)
        error = caught.exception
        self.assertEqual((error.code, error.token.line, error.token.column), ('S_SYNTAX', 2, len(header) + 1))

    def test_nested_expression_and_statement_groups(self):
        branches = ''.join('  ' * level + 'if n == 0\n' for level in range(1, 41))
        value = '(' * 60 + 'n' + ')' * 60
        source = 'module t\npub fn f(n:word):word\n' + branches + '  ' * 41 + f'return {value}\n  return n'
        worker, = parse(source)['declarations']
        self.assertEqual(sum(row[0] == 'eq' for row in worker['body']), 40)

    def test_unterminated_comment_is_a_syntax_error(self):
        with self.assertRaises(Diagnostic) as caught:
            parse('module t\npub fn f(n:word):word => n /* return n')
        self.assertEqual(caught.exception.code, 'S_SYNTAX')

    def test_missing_indented_body_reports_the_opening_line(self):
        opening = 'module t\npub fn first(x:bool):bool\n'
        neighbor = 'pub fn next(x:bool):bool => x\n'
        for body, boundary, line, column in [
            ('  if x\n', neighbor, 3, 3),
            ('  while x\n', '', 3, 3),
            ('  if x\n    while x\n', neighbor, 4, 5),
            ('  match x\n    true =>\n', 'domain N = 0..=1', 4, 5),
        ]:
            with self.subTest(body=body, boundary=boundary), self.assertRaises(Diagnostic) as caught:
                parse(opening + body + boundary)
            error = caught.exception
            self.assertEqual((error.code, error.token.line, error.token.column), ('S_SYNTAX', line, column))
            self.assertIn('expected an indented block', error.message)
