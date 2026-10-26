"""Public source/diagnostic contracts, not snapshots of compiler internals."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from compiler.frontend import Checked, Diagnostic, compile_source
from oracles import KNOWN, expected

PREFIX = 'module t; domain N = 0..10; '


class SourceContracts(unittest.TestCase):
    def test_known_oracle_answers(self):
        for entry, inputs, answer in KNOWN:
            with self.subTest(entry=entry, inputs=inputs):
                self.assertEqual(expected(entry, inputs), answer)

    def test_rejections(self):
        cases = [
            ('pub f(n:N)->N { return missing; }', 'S_NAME'),
            ('pub f(n:N)->N { x := 0; return n; }', 'S_INFERENCE'),
            ('pub f(n:N)->N { return 11; }', 'S_CONSTANT'),
            ('pub f(n:N)->N { return (10 + 1) - 1; }', 'S_CONSTANT'),
            ('pub f(n:N)->N { return n / 2; }', 'S_UNSUPPORTED'),
            ('pub f(n:N)->N { if n { return n; } return n; }', 'S_TYPE'),
            ('pub f(n:N)->N { return true; }', 'S_TYPE'),
            ('pub f(n:N)->N { return N(true); }', 'S_TYPE'),
            ('pub f(n:N)->N { return f(n); }', 'S_UNSUPPORTED'),
            ('pub f(n:N)->N { x := n; x := n; return x; }', 'S_DUPLICATE'),
            ('pub f(n:N)->N { break; }', 'S_CONTROL'),
            ('pub f(n:N)->N { if n == 0 { return n; } }', 'S_RETURN'),
            ('domain Other = 0..10; pub f(n:N)->Other { return n; }', 'S_TYPE'),
            ('domain Signed = -1..10;', 'S_UNSUPPORTED'),
            ('domain Big = 0..4294967296;', 'S_UNSUPPORTED'),
            ('domain Bad = 10..0;', 'S_DOMAIN'),
            ('import std.files;', 'S_UNSUPPORTED'),
            ('pub f(n:N)->N { if n == 0 { x := n; } return x; }', 'S_NAME'),
            ('pub f(n:N)->N { return 0 + 4294967296; }', 'S_UNSUPPORTED'),
            ('pub f(n:N)->N { return n }', 'S_SYNTAX'),
            ('pub f(a:Bool,b:Bool,c:Bool)->Bool { return a == b == c; }', 'S_SYNTAX'),
            ('pub f(n:N)->Bool { return n < n < n; }', 'S_SYNTAX'),
            ('pub f(n)->N { return n; }', 'S_SIGNATURE'),
            ('f(n)->N { return 0; }', 'S_INFERENCE'),
            ('domain Other = 0..10; id(n)->N { return n; } pub f(n:Other)->N { return id(n); }', 'S_TYPE'),
            ('domain Other = 0..10; pub f()->N { x := 1; a := N(x); b := Other(x); return a; }', 'S_INFERENCE'),
        ]
        for source, code in cases:
            with self.subTest(source=source):
                with self.assertRaises(Diagnostic) as caught:
                    Checked(PREFIX + source)
                self.assertEqual(caught.exception.code, code)
                self.assertGreater(caught.exception.token.column, 0)

    def test_source_location(self):
        with self.assertRaises(Diagnostic) as caught:
            Checked('module t;\ndomain N = 0..10;\npub f(n:N)->N {\n  return missing;\n}')
        self.assertEqual((caught.exception.code, caught.exception.token.line,
                          caught.exception.token.column), ('S_NAME', 4, 10))

    def test_api_contract_not_body_fingerprint(self):
        a = Checked(PREFIX + 'pub f(n:N)->N { return n; }').api()
        b = Checked(PREFIX + 'pub f(n:N)->N { return n + 0; }').api()
        c = Checked(PREFIX.replace('0..10', '0..9') + 'pub f(n:N)->N { return n; }').api()
        self.assertEqual(a['fingerprint'], b['fingerprint'])
        self.assertNotEqual(a['fingerprint'], c['fingerprint'])

    def test_selected_api_is_closed_and_changes_only_with_its_contract(self):
        source = PREFIX + 'domain Other = 0..20; pub f(n:N)->N { return n; } pub g(n:Other)->Other { return n; }'
        api = Checked(source).api('f')
        self.assertEqual(api['domains'], {'N': [0, 10]})
        self.assertEqual(set(api['functions']), {'f'})
        self.assertEqual(api, Checked(source.replace('0..20', '0..30')).api('f'))
        self.assertNotEqual(api['fingerprint'], Checked(source.replace('0..10', '0..9')).api('f')['fingerprint'])
        for entry in ('missing', 'private'):
            with self.assertRaises(Diagnostic) as caught:
                Checked(source + 'private(n:N)->N { return n; }').api(entry)
            self.assertEqual(caught.exception.code, 'S_ENTRY')

    def test_transport_and_entry(self):
        source = PREFIX + 'pub f(n:N)->N { return n; }'
        for entry, args, code in [('missing', [0], 'S_ENTRY'), ('f', [], 'S_INPUT'),
                                  ('f', [-1], 'S_INPUT'), ('f', [True], 'S_INPUT'),
                                  ('f', [2**64], 'S_INPUT')]:
            with self.subTest(entry=entry, args=args):
                with self.assertRaises(Diagnostic) as caught:
                    compile_source(source, entry, args)
                self.assertEqual(caught.exception.code, code)

    def test_private_parameter_inference_preserves_explicit_contract(self):
        explicit = PREFIX + 'id(n:N)->N { return n; } pub f(n:N)->N { return id(n); }'
        inferred = explicit.replace('id(n:N)', 'id(n)')
        a, _, api_a = compile_source(explicit, 'f', [4])
        b, _, api_b = compile_source(inferred, 'f', [4])
        self.assertEqual(a, b)
        self.assertEqual(api_a, api_b)

    def test_inference_is_independent_of_declaration_order(self):
        domain = PREFIX + 'domain Other = 0..20; '
        helper = 'narrow(x)->N { return N(x); }'
        entry = 'pub f(n:Other)->N { return narrow(n); }'
        a, _, api_a = compile_source(domain + helper + entry, 'f', [5])
        b, _, api_b = compile_source(domain + entry + helper, 'f', [5])
        self.assertEqual(a, b)
        self.assertEqual(api_a, api_b)

    def test_inferred_unused_parameter_uses_all_calls_not_a_default(self):
        source = PREFIX + 'ignore(x)->N { return 0; } pub f(n:Bool)->N { return ignore(n); }'
        self.assertEqual(Checked(source).functions['ignore'].parameter_types[0].root().name, 'Bool')
        conflict = PREFIX + 'ignore(x)->N { return 0; } pub f(n:N)->N { return ignore(n); } pub g(n:Bool)->N { return ignore(n); }'
        with self.assertRaises(Diagnostic) as caught:
            Checked(conflict)
        self.assertEqual(caught.exception.code, 'S_TYPE')

    def test_source_and_budget_controls(self):
        with self.assertRaises(Diagnostic) as caught:
            Checked(' ' * 65537)
        self.assertEqual(caught.exception.code, 'S_LIMIT')
        with self.assertRaises(Diagnostic):
            Checked(PREFIX + 'pub f(n:N)->N { /* return n; }')
        for source in [PREFIX + 'pub f(n:N)->N { return ' + '1' * 70 + '; }',
                       PREFIX + 'pub f(n:N)->N { ' + 'if n == 0 { return n; } else ' * 40 + '{ return n; }}',
                       PREFIX + 'pub f(n:N)->N { return ' + '+'.join(['n'] * 80) + '; }']:
            with self.assertRaises(Diagnostic) as caught:
                Checked(source)
            self.assertEqual(caught.exception.code, 'S_LIMIT')

    def test_long_inference_chain_has_a_diagnostic_not_a_python_failure(self):
        bindings = 'x0 := 0;' + ''.join(f'x{i} := x{i-1};' for i in range(1, 1400))
        source = PREFIX + 'pub f()->N {' + bindings + 'return x1399;}'
        Checked(source)
        with self.assertRaises(Diagnostic) as caught:
            compile_source(source, 'f', [])
        self.assertEqual(caught.exception.code, 'S_LIMIT')


if __name__ == '__main__':
    unittest.main()
