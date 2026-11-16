"""Source budgets and syntax errors belong to the parser."""
import unittest

from surface.tests.native import Diagnostic, declarations, parse


class ParserLimits(unittest.TestCase):
    def test_parentheses_override_multiplication_precedence(self):
        for expression, outer, inner, child in [('a + b * c', '+', '*', 'rhs'), ('(a + b) * c', '*', '+', 'lhs')]:
            with self.subTest(expression=expression):
                source = f'module t; pub f(a:N, b:N, c:N)->N {{ return {expression}; }}'
                node = declarations(source)['f']['body']['statements'][0]['value']
                self.assertEqual(node['op']['text'], outer)
                self.assertEqual(node[child]['op']['text'], inner)

    def test_source_literal_and_nesting_budgets(self):
        prefix = 'module t; domain N = 0..10; pub f(n:N)->N { '
        for source in (' ' * 65537, prefix + 'return ' + '1' * 70 + '; }',
                       prefix + 'if n == 0 { return n; } else ' * 40 + '{ return n; }}'):
            with self.subTest(length=len(source)), self.assertRaises(Diagnostic) as caught:
                parse(source)
            self.assertEqual(caught.exception.code, 'S_LIMIT')

    def test_tasks_share_the_enclosing_block_depth(self):
        source = 'module t; f()->Bool {' + 'x := spawn g {' * 33 + 'return true;' + '};' * 33 + '}'
        with self.assertRaises(Diagnostic) as caught:
            parse(source)
        self.assertEqual(caught.exception.code, 'S_LIMIT')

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
