"""Returned-result contracts, unsupported uses and closed public interfaces."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from compiler.frontend import Checked, Diagnostic, compile_source

PREFIX = 'module t; domain N = 0..10; domain E = 20..21; '


class ResultSourceContracts(unittest.TestCase):
    def test_payload_contract_rejections(self):
        cases = [
            ('pub f()->Result[N,E] { return 0; }', 'S_RESULT'),
            ('pub f()->Result[N,E] { return Ok(); }', 'S_ARITY'),
            ('pub f()->Result[N,E] { return Err(20,21); }', 'S_ARITY'),
            ('pub f()->Result[N,E] { return Ok(true); }', 'S_TYPE'),
            ('pub f()->Result[N,E] { return Err(0); }', 'S_CONSTANT'),
            ('pub f(n:E)->Result[N,E] { return Ok(n); }', 'S_TYPE'),
            ('pub f()->Result[Bool,E] { return Ok(0); }', 'S_TYPE'),
            ('pub f()->Result[N,Missing] { return Ok(0); }', 'S_TYPE'),
            ('pub f(n:N)->Result[N,E] { if n == 0 { return Ok(n); } }', 'S_RETURN'),
        ]
        for body, code in cases:
            with self.subTest(body=body), self.assertRaises(Diagnostic) as caught:
                Checked(PREFIX + body)
            self.assertEqual(caught.exception.code, code)
            self.assertGreater(caught.exception.token.column, 0)

    def test_unsupported_compositions_reject(self):
        cases = [
            ('pub f()->Result[Result[N,E],E] { return Ok(0); }', 'S_UNSUPPORTED'),
            ('pub f()->Result[N,Result[N,E]] { return Ok(0); }', 'S_UNSUPPORTED'),
            ('pub f()->Other[N,E] { return Ok(0); }', 'S_UNSUPPORTED'),
            ('g()->Result[N,E] { return Ok(0); } pub f()->N { return g(); }', 'S_UNSUPPORTED'),
            ('g()->Result[N,E] { return Ok(0); } pub f()->N { x := g(); return 0; }', 'S_UNSUPPORTED'),
            ('pub f()->Result[N,E] { return Ok(Err(20)); }', 'S_NAME'),
        ]
        for body, code in cases:
            with self.subTest(body=body), self.assertRaises(Diagnostic) as caught:
                Checked(PREFIX + body)
            self.assertEqual(caught.exception.code, code)
        with self.assertRaises(Diagnostic) as caught:
            compile_source(PREFIX + 'pub f()->Result[N,E] { return Ok(0); }', 'f', [])
        self.assertEqual(caught.exception.code, 'S_UNSUPPORTED')
        self.assertIn('emit-core-export', caught.exception.message)

    def test_api_closes_both_payload_contracts(self):
        source = PREFIX + 'domain Unused = 0..1; pub f()->Result[N,E] { return Ok(0); }'
        api = Checked(source).api('f')
        self.assertEqual(api['domains'], {'N': [0, 10], 'E': [20, 21]})
        self.assertEqual(api['functions']['f']['result'], {'Result': ['N', 'E']})
        self.assertEqual(api, Checked(source.replace('return Ok(0)', 'return Err(20)')).api('f'))
        self.assertNotEqual(api['fingerprint'], Checked(source.replace('20..21', '20..22')).api('f')['fingerprint'])
        self.assertNotEqual(api['fingerprint'], Checked(source.replace('Result[N,E]', 'Result[E,N]').replace('Ok(0)', 'Err(0)')).api('f')['fingerprint'])

    def test_contextual_constructor_names_preserve_scalar_functions(self):
        source = PREFIX + 'Ok(n:N)->N { return n; } Err(n:N)->N { return n; } pub f(n:N)->N { return Ok(Err(n)); }'
        compile_source(source, 'f', [3])
        # Constructor context applies only at the outer returned Result, so the
        # inner Ok remains an ordinary checked scalar call.
        Checked(source + 'pub g(n:N)->Result[N,E] { return Ok(Ok(n)); }')


if __name__ == '__main__':
    unittest.main()
