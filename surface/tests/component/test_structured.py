"""Closed nominal outcome source contracts and bounded payload diagnostics."""
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from surface.tests.native import Diagnostic, check, compile_source, export

PREFIX = 'module t; domain N = 0..10; domain E = 20..21; '
SUMS = 'sum S { Ready, One(N), Two(N,E) } sum T { Ready, One(N), Two(N,E) } '


class StructuredContracts(unittest.TestCase):
    def rejected(self, source, code):
        with self.assertRaises(Diagnostic) as caught:
            check(PREFIX + source)
        self.assertEqual(caught.exception.code, code)
        self.assertGreater(caught.exception.token.column, 0)

    def test_helper_cannot_name_its_own_result_alternative(self):
        # Before the fix, a returned Count(0) constructed tag1, while storing the
        # same expression before returning called the helper and produced tag0.
        source = 'sum Reply {Empty,Count(N)} Count(n:N)->Reply{if n==0{return Empty();}return Count(n);}'
        for body in ('pub a()->Reply{return Count(0);}',
                     'pub b()->Reply{r:=Count(0);return r;}',
                     'pub c()->Reply{r:Reply:=Count(0);return r;}'):
            with self.subTest(body=body):
                self.rejected(source + body, 'S_DUPLICATE')
        self.rejected(SUMS + 'Ready()->S{return One(1);} pub f()->S{return Ready();}', 'S_DUPLICATE')
        self.rejected('Ok(n:N)->Result[N,E]{return Err(20);} pub f()->Result[N,E]{return Ok(0);}', 'S_DUPLICATE')
        self.rejected('Err(n:E)->Result[N,E]{return Ok(0);} pub f()->Result[N,E]{return Err(20);}', 'S_DUPLICATE')

    def test_invalid_declarations_and_recursive_storage(self):
        for decl, code in [
            ('sum S {}', 'S_UNSUPPORTED'),
            ('sum S { A, A }', 'S_DUPLICATE'),
            ('sum S { _, A }', 'S_SYNTAX'),
            ('sum S[T] { A(T) }', 'S_UNSUPPORTED'),
            ('sum S { A(Missing) }', 'S_TYPE'),
            ('sum S { A(S) }', 'S_TYPE'),
            ('sum S { A } sum S { B }', 'S_DUPLICATE'),
        ]:
            with self.subTest(decl=decl):
                self.rejected(decl + 'pub f()->N{return 0;}', code)

    def test_previous_three_field_declaration_refusal_is_promoted(self):
        # Preserve the exact formerly refused source as a positive control.
        check(PREFIX + 'sum S { A(N,N,N) }' + 'pub f()->N{return 0;}')

    def test_exact_nominal_and_constructor_contracts(self):
        for body, code in [
            ('pub f()->S{r:T:=Ready();return r;}', 'S_TYPE'),
            ('pub f()->S{r:=Ready();return r;}', 'S_INFERENCE'),
            ('pub f()->S{return One();}', 'S_ARITY'),
            ('pub f()->S{return Two(0);}', 'S_ARITY'),
            ('pub f()->S{return Ready(0);}', 'S_ARITY'),
            ('pub f()->S{return Two(0,0);}', 'S_CONSTANT'),
            ('pub f()->S{return Two(true,20);}', 'S_TYPE'),
            ('pub f()->S{return Err(20);}', 'S_TYPE'),
            ('pub f()->S{return 0;}', 'S_RESULT'),
            ('pub f()->Result[S,E]{return Ok(0);}', 'S_RESULT'),
            ('g()->S{return Ready();} pub f()->N{return g();}', 'S_UNSUPPORTED'),
            ('pub f()->S{r:S:=Ready();r=0;return r;}', 'S_RESULT'),
        ]:
            with self.subTest(body=body):
                self.rejected(SUMS + body, code)

    def test_recursive_return_of_wide_nested_outcome(self):
        checked = check(PREFIX + """
sum S { A(N,N,N,Result[N,E]) }
f(n:N)->S {
  if n==0 { return A(1,2,3,Ok(4)); }
  return f(n-1);
}
pub score(n:N)->N {
  match f(n) {
    A(_,_,third,r)=>{ match r { Ok(v)=>return third+v; Err(_)=>return 0; } }
  }
}
""")
        native = Path(__file__).resolve().parents[3] / 'core/.lake/build/bin/nativeC'
        with tempfile.TemporaryDirectory() as directory:
            unit = Path(directory) / 'nested.vive'
            for mode in ('inline', 'shared'):
                unit.write_text(export(checked, 'score', calls=mode)[0])
                result = subprocess.check_output([native, 'reference', unit, 'surface_export', '3'])
                self.assertEqual(json.loads(result)['result'], 7)

    def test_previous_public_sum_input_refusal_is_promoted(self):
        check(PREFIX + SUMS + 'pub f(s:S)->N{return 0;}')

    def test_exhaustive_patterns_and_binding_scope(self):
        arms = ['Ready=>{return 0;} One(v)=>{return v;}',
                'Ready=>{return 0;} One(v)=>{return v;} Two(v)=>{return v;}',
                'Ready=>{return 0;} One(v)=>{return v;} Two(v,v)=>{return v;}',
                'Ready=>{return 0;} One(v)=>{return v;} Two(v,e)=>{return e;}',
                'Ready=>{return 0;} One(v)=>{return v;} Two(v,e)=>{return v;} Ready=>{return 0;}',
                'Missing=>{return 0;} One(v)=>{return v;} Two(v,e)=>{return v;}']
        for body, code in zip(arms, ('S_MATCH','S_MATCH','S_DUPLICATE','S_TYPE','S_MATCH','S_MATCH')):
            with self.subTest(body=body):
                self.rejected(SUMS + 'pub f()->N{r:S:=Ready();match r{'+body+'}}', code)
        self.rejected(SUMS + 'pub f()->N{r:S:=Ready();match r{Ready=>{} One(v)=>{} Two(v,e)=>{}}return v;}', 'S_NAME')

    def test_closed_api_tracks_nominal_tags_order_and_payloads(self):
        source = PREFIX + SUMS + 'pub f()->S{return Ready();}'
        api = check(source).api('f')
        self.assertEqual(api['functions']['f']['result'], 'S')
        self.assertEqual(api['sums'], {'S': [['Ready', []], ['One', ['N']], ['Two', ['N','E']]]})
        self.assertEqual(api['domains'], {'N': [0,10], 'E': [20,21]})
        self.assertEqual(api, check(source.replace('return Ready()', 'return Two(0,20)')).api('f'))
        for changed in (source.replace('Ready, One(N)', 'One(N), Ready'), source.replace('Two(N,E)', 'Two(E,N)'), source.replace('->S', '->T')):
            self.assertNotEqual(api['fingerprint'], check(changed).api('f')['fingerprint'])

    def test_corpus_lowers_with_each_width_and_strategy(self):
        source = (Path(__file__).resolve().parents[1] / 'structured/outcomes.vive').read_text()
        checked = check(source)
        for name, fn in checked.functions.items():
            if fn['public']:
                export(checked, name)
                export(checked, name, calls="shared")
        compile_source(source, 'scalar', [True])
        # A one-alternative nullary type needs a tag, no fictitious payload.
        source = PREFIX + 'sum Single{Done} pub f()->Single{return Done();}'
        export(check(source), 'f')

    def test_constructor_names_stay_contextual(self):
        check(PREFIX + SUMS + 'Ready(n:N)->N{return n;} pub f()->N{x:=Ready(3);return x;}')
        check(PREFIX + SUMS + 'Ready(n:N)->N{return n;} pub f()->S{return One(Ready(3));}')
        source = PREFIX + SUMS + 'domain Ready=0..10; pub f()->Ready{x:=Ready(3);return x;}'
        compile_source(source, 'f', [])
        check(source + 'pub g()->S{return Ready();}')
