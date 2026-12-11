"""Expression syntax and diagnostic locations."""
import unittest

from surface.tests.native import Diagnostic, declarations, parse


class Parser(unittest.TestCase):
    def test_parentheses_override_multiplication_precedence(self):
        for expression, outer, inner, child in [('a + b * c', '+', '*', 'rhs'), ('(a + b) * c', '*', '+', 'lhs')]:
            with self.subTest(expression=expression):
                source = f'module t; pub f(a:N, b:N, c:N)->N {{ return {expression}; }}'
                node = declarations(source)['f']['body']['statements'][0]['value']
                self.assertEqual(node['op']['text'], outer)
                self.assertEqual(node[child]['op']['text'], inner)

    def test_unfinished_wide_signature_reports_the_end_of_input(self):
        header = 'pub f(' + ','.join(f'p{i}:N' for i in range(16384))
        with self.assertRaises(Diagnostic) as caught:
            parse('module t;\n' + header)
        error = caught.exception
        self.assertEqual((error.code, error.token.line, error.token.column), ('S_SYNTAX', 2, len(header) + 1))

    def test_nested_expression_and_statement_groups(self):
        source = ('module t; pub f(n:N)->N {' + 'if n == 0 {' * 40 +
                  'return ' + '(' * 60 + 'n' + ')' * 60 + ';' + '}' * 40 + 'return n;}')
        first = declarations(source)['f']['body']['statements'][0]
        self.assertEqual(first['kind'], 'branch')

    def test_unterminated_comment_is_a_syntax_error(self):
        with self.assertRaises(Diagnostic) as caught:
            parse('module t; domain N = 0..10; pub f(n:N)->N { /* return n; }')
        self.assertEqual(caught.exception.code, 'S_SYNTAX')

    def test_unclosed_block_reports_the_opening_brace(self):
        opening = 'module t;\npub first(x:Bool)->Bool\n{\n'
        neighbor = 'pub next(x:Bool)->Bool { return x; }\n'
        for body, boundary, line, location in [
            ('  return x;\n', neighbor, 5, '3:1'),
            ('  return x;\n', '', 5, '3:1'),
            ('  if x\n  {\n    return x;\n', neighbor, 7, '5:3'),
            ('  match x {\n    Yes => { return x; }\n', 'domain N = 0..1;', 6, '4:11'),
        ]:
            with self.subTest(body=body, boundary=boundary), self.assertRaises(Diagnostic) as caught:
                parse(opening + body + boundary)
            error = caught.exception
            self.assertEqual((error.code, error.token.line, error.token.column), ('S_SYNTAX', line, 1))
            self.assertIn(f'opened at {location}', error.message)
