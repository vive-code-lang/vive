"""Source-visible contracts for the bounded forwarding extension."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from compiler.frontend import Checked, Diagnostic

PREFIX = 'module t; domain N = 0..10; domain E = 20..21; '


class ForwardingContracts(unittest.TestCase):
    def test_exact_nominal_payload_contracts(self):
        helper = 'g(n:N)->Result[N,E] { return Ok(n); } '
        for result in ('Result[E,N]', 'Result[Bool,E]', 'Result[N,Bool]', 'Result[Other,E]'):
            with self.subTest(result=result), self.assertRaises(Diagnostic) as caught:
                Checked(PREFIX + 'domain Other = 0..10; ' + helper +
                        f'pub f(n:N)->{result} {{ return g(n); }}')
            self.assertEqual(caught.exception.code, 'S_TYPE')
            self.assertIn('match exactly', caught.exception.message)

    def test_arity_names_and_scalar_uses(self):
        helper = 'g(n:N)->Result[N,E] { return Ok(n); } '
        for body, code in [
            ('pub f()->Result[N,E] { return g(); }', 'S_ARITY'),
            ('pub f()->Result[N,E] { return g(0,1); }', 'S_ARITY'),
            ('pub f()->Result[N,E] { return missing(); }', 'S_NAME'),
            ('pub f()->Result[N,E] { return g(true); }', 'S_TYPE'),
            ('pub f()->Result[N,E] { return g(11); }', 'S_CONSTANT'),
            ('pub f()->Result[N,E] { return Ok(g(0)); }', 'S_UNSUPPORTED'),
            ('pub f()->Result[N,E] { x := g(0); return Ok(0); }', 'S_UNSUPPORTED'),
            ('scalar()->N { return 0; } pub f()->Result[N,E] { return scalar(); }', 'S_RESULT'),
        ]:
            with self.subTest(body=body), self.assertRaises(Diagnostic) as caught:
                Checked(PREFIX + helper + body)
            self.assertEqual(caught.exception.code, code)

    def test_recursion_and_call_depth_still_reject(self):
        for body in ('pub f(n:N)->Result[N,E] { return f(n); }',
                     'pub f(n:N)->Result[N,E] { return g(n); } g(n)->Result[N,E] { return f(n); }'):
            with self.assertRaises(Diagnostic) as caught:
                Checked(PREFIX + body)
            self.assertEqual(caught.exception.code, 'S_UNSUPPORTED')
        chain = ' '.join(f'f{i}(n:N)->Result[N,E] {{ return f{i+1}(n); }}' for i in range(13))
        with self.assertRaises(Diagnostic) as caught:
            Checked(PREFIX + chain + 'f13(n:N)->Result[N,E] { return Ok(n); }')
        self.assertEqual(caught.exception.code, 'S_LIMIT')

    def test_source_location_of_forwarded_contract_mismatch(self):
        source = 'module t;\ndomain N = 0..10;\ndomain E = 20..21;\n' \
                 'g()->Result[E,N] { return Err(0); }\n' \
                 'pub f()->Result[N,E] {\n  return g();\n}'
        with self.assertRaises(Diagnostic) as caught:
            Checked(source)
        self.assertEqual((caught.exception.code, caught.exception.token.line,
                          caught.exception.token.column), ('S_TYPE', 6, 10))

    def test_api_and_inference_ignore_helper_order(self):
        helper = 'g(n)->Result[N,E] { return Ok(n); } '
        entry = 'pub f(n:N)->Result[N,E] { return g(n); }'
        before = Checked(PREFIX + helper + entry)
        after = Checked(PREFIX + entry + helper)
        direct = Checked(PREFIX + entry.replace('g(n)', 'Ok(n)'))
        self.assertEqual(before.api('f'), after.api('f'))
        self.assertEqual(before.api('f'), direct.api('f'))
        self.assertEqual(after.functions['g'].parameter_types[0].root().name, 'N')

    def test_forwarding_is_terminal_and_must_cover_all_paths(self):
        helper = 'g(n:N)->Result[N,E] { return Ok(n); } '
        for body, code in [
            ('pub f(n:N)->Result[N,E] { if n == 0 { return g(n); } }', 'S_RETURN'),
            ('pub f(n:N)->Result[N,E] { return g(n); return Ok(0); }', 'S_UNSUPPORTED'),
        ]:
            with self.assertRaises(Diagnostic) as caught:
                Checked(PREFIX + helper + body)
            self.assertEqual(caught.exception.code, code)


if __name__ == '__main__':
    unittest.main()
