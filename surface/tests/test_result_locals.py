"""Source contracts for copyable scalar-payload Results."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from compiler.frontend import Checked, Diagnostic, compile_source
from compiler.shared import emit_shared

PREFIX = 'module t; domain N = 0..10; domain E = 0..2; domain Other = 0..10; '
HELPER = 'g(n:N)->Result[N,E] { return Ok(n); } '


class ResultLocalContracts(unittest.TestCase):
    def rejected(self, body, code):
        with self.assertRaises(Diagnostic) as caught:
            Checked(PREFIX + HELPER + body)
        self.assertEqual(caught.exception.code, code)
        self.assertGreater(caught.exception.token.column, 0)
        return caught.exception

    def test_result_contracts_and_closed_constructor_context(self):
        for body, code in [
            ('r := Ok(0); return r;', 'S_INFERENCE'),
            ('r := Err(0); return r;', 'S_INFERENCE'),
            ('r:Result[N,Missing] := Ok(0); return r;', 'S_TYPE'),
            ('r:Result[N,E] := Ok(true); return r;', 'S_TYPE'),
            ('r:Result[N,E] := Err(3); return r;', 'S_CONSTANT'),
            ('r:Result[N,E] := Ok(); return r;', 'S_ARITY'),
            ('r:Result[N,E] := Err(0,1); return r;', 'S_ARITY'),
            ('r:Result[Other,E] := g(0); return Ok(0);', 'S_TYPE'),
            ('r := g(0); r = Ok(Other(0)); return r;', 'S_TYPE'),
            ('r := g(0); r = 0; return r;', 'S_RESULT'),
            ('r:N := g(0); return Ok(r);', 'S_TYPE'),
            ('r := 0; r = g(0); return r;', 'S_TYPE'),
            ('r := g(0); r := g(1); return r;', 'S_DUPLICATE'),
            ('if true { r := g(0); } return r;', 'S_NAME'),
            ('r := g(0); return Ok(r);', 'S_TYPE'),
            ('r := g(0); return g(r);', 'S_TYPE'),
            ('r := g(0); if r == r { return r; } return r;', 'S_TYPE'),
            ('r:Result[Result[N,E],E] := Ok(0); return r;', 'S_UNSUPPORTED'),
            ('r:Other[N,E] := Ok(0); return r;', 'S_UNSUPPORTED'),
            ('r := g(0); match r { Ok(v)=>{return r;} }', 'S_MATCH'),
        ]:
            with self.subTest(body=body):
                self.rejected('pub f()->Result[N,E] {' + body + '}', code)

    def test_parameters_and_inference_cannot_smuggle_results(self):
        self.rejected('f(r)->N{r=g(0);return 0;} pub h()->N{return f(0);}', 'S_TYPE')
        # Public copyable inputs are now explicit contracts, not a coercion.
        Checked(PREFIX + 'pub f(r:Result[N,E])->N{return 0;}')
        # Former unsupported case: a closed helper result now fixes the input.
        Checked(PREFIX + HELPER + 'f(r)->N{return 0;} pub h()->N{r:=g(0);return f(r);}')
        self.rejected('pub f()->N { r:=g(0); return r; }', 'S_TYPE')
        self.rejected('pub f()->Result[N,E] { r:=f();return r; }', 'S_UNSUPPORTED')

    def test_initializer_uses_outer_binding_and_scalar_constructor_names(self):
        Checked(PREFIX + HELPER + 'pub f(n:N)->Result[N,E]{r:=g(n);if n>0{r:=r;return r;}return r;}')
        Checked(PREFIX + 'Ok(n:N)->N{return n;} pub f()->N{x:=Ok(1);return x;}')
        Checked(PREFIX + HELPER + 'pub f(n:N)->Result[N,E]{r:Result[N,E]:=Ok(n);r=Err(0);return r;}')
        compile_source('module t; domain Ok=0..10; pub f()->Ok{x:=Ok(1);return x;}', 'f', [])

    def test_api_ignores_local_storage(self):
        direct = Checked(PREFIX + HELPER + 'pub f(n:N)->Result[N,E]{return g(n);}')
        local = Checked(PREFIX + HELPER + 'pub f(n:N)->Result[N,E]{r:=g(n);s:=r;r=Err(0);return s;}')
        self.assertEqual(direct.api('f'), local.api('f'))

    def test_frozen_corpus_lowers_both_strategies_and_scalar_entry(self):
        path = Path(__file__).parent / 'results' / 'locals.vive'
        checked = Checked(path.read_text())
        from compiler.frontend import Emitter
        for name, fn in checked.functions.items():
            if fn.public:
                for emitter in (lambda: Emitter(checked).program_export(name), lambda: emit_shared(checked, name)):
                    source, mapping = emitter()
                    self.assertIn('proc surface_export', source)
                    self.assertTrue(mapping)
        compile_source(path.read_text(), 'scalar', [3])

    def test_mismatch_reports_value_location(self):
        error = self.rejected('pub f()->Result[N,E]{\n r:Result[Other,E]:=Ok(0);\n return r;}', 'S_TYPE')
        self.assertEqual((error.token.line, error.token.column), (3, 9))


if __name__ == '__main__':
    unittest.main()
