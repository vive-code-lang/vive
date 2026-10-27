"""Source contracts for exhaustive matching of scalar Result calls."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from compiler.frontend import Checked, Diagnostic

PREFIX = 'module t; domain N = 0..10; domain E = 20..21; '
HELPER = 'g(n:N)->Result[N,E] { return Ok(n); } '


class MatchingContracts(unittest.TestCase):
    def rejected(self, body, code):
        with self.assertRaises(Diagnostic) as caught:
            Checked(PREFIX + HELPER + body)
        self.assertEqual(caught.exception.code, code)
        return caught.exception

    def test_exhaustive_and_unique_arms(self):
        for arms in ('', 'Ok(v)=>{return v;}', 'Err(e)=>{return 0;}',
                     'Ok(v)=>{return v;} Ok(w)=>{return w;} Err(e)=>{return 0;}',
                     '_=>{return 0;}', 'Some(v)=>{return v;} Err(e)=>{return 0;}'):
            with self.subTest(arms=arms):
                self.rejected('pub f(n:N)->N {match g(n){' + arms + '}}', 'S_MATCH')

    def test_payload_contracts_and_scope(self):
        self.rejected('pub f(n:N)->N {match g(n){Ok(v)=>{return v;} Err(e)=>{return e;}}}', 'S_TYPE')
        self.rejected('pub f(n:N)->N {match g(n){Ok(v)=>{n=v;} Err(e)=>{n=0;}} return v;}', 'S_NAME')
        self.rejected('pub f(n:N)->N {match g(n){Ok(v)=>{return v;} Err(e)=>{return v;}}}', 'S_NAME')
        self.rejected('pub f(n:N)->N {match g(n){Ok(_)=>{return _;} Err(e)=>{return 0;}}}', 'S_NAME')
        self.rejected('pub f(n:N)->N {match g(n){Ok(v)=>{v:=0;return v;} Err(e)=>{return 0;}}}', 'S_DUPLICATE')
        # An arm introduces a lexical scope and may shadow an outer binding.
        Checked(PREFIX + HELPER + 'pub f(n:N)->N {match g(n){Ok(n)=>{return n;} Err(n)=>{return 0;}}}')

    def test_direct_result_call_and_arguments(self):
        for value, code in [('n', 'S_MATCH'), ('n+1', 'S_MATCH'), ('missing(n)', 'S_NAME'),
                            ('g()', 'S_ARITY'), ('g(true)', 'S_TYPE'), ('g(11)', 'S_CONSTANT')]:
            with self.subTest(value=value):
                self.rejected(f'pub f(n:N)->N {{match {value}{{Ok(v)=>{{return v;}} Err(e)=>{{return 0;}}}}}}', code)
        self.rejected('scalar(n:N)->N{return n;} pub f(n:N)->N {match scalar(n){Ok(v)=>{return v;} Err(e)=>{return 0;}}}', 'S_MATCH')

    def test_termination_and_loop_context(self):
        self.rejected('pub f(n:N)->N {match g(n){Ok(v)=>{return v;} Err(e)=>{n=0;}}}', 'S_RETURN')
        self.rejected('pub f(n:N)->N {match g(n){Ok(v)=>{return v;} Err(e)=>{return 0;}} return 0;}', 'S_UNSUPPORTED')
        self.rejected('pub f(n:N)->N {match g(n){Ok(v)=>{break;} Err(e)=>{return 0;}}}', 'S_CONTROL')
        self.rejected('pub f(n:N)->N {match g(n){Ok(v)=>{continue;} Err(e)=>{return 0;}}}', 'S_CONTROL')

    def test_inference_and_public_api(self):
        helper = 'g(n)->Result[N,E]{return Ok(n);} '
        entry = 'pub f(n:N)->N{match g(n){Ok(v)=>{return v;} Err(_)=>{return 0;}}}'
        a = Checked(PREFIX + helper + entry)
        b = Checked(PREFIX + entry + helper)
        direct = Checked(PREFIX + 'pub f(n:N)->N{return n;}')
        self.assertEqual(a.api('f'), b.api('f'))
        self.assertEqual(a.api('f'), direct.api('f'))
        self.assertEqual(b.functions['g'].parameter_types[0].root().name, 'N')

    def test_recursion_and_match_location(self):
        self.rejected('pub f(n:N)->Result[N,E]{match f(n){Ok(v)=>{return Ok(v);} Err(e)=>{return Err(e);}}}', 'S_UNSUPPORTED')
        diagnostic = self.rejected('pub f(n:N)->N {\n match g(n) {\n Ok(v)=>{return v;}\n }\n}', 'S_MATCH')
        self.assertEqual((diagnostic.token.line, diagnostic.token.column), (2, 2))


if __name__ == '__main__':
    unittest.main()
