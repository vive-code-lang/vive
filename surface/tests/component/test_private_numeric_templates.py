"""Closed numeric instances preserve nominal identity and ordinary checked calls."""
from pathlib import Path
import tempfile
import unittest

from surface.tests.native import Diagnostic, export, load

PACKET = Path(__file__).resolve().parents[1]/'inference/private-numeric-generics'


class PrivateNumericTemplates(unittest.TestCase):
    def checked(self, source):
        return load(PACKET/'candidate.vive', source=source)

    def refuses(self, source, code, fragment=None):
        with self.assertRaises(Diagnostic) as caught:
            self.checked(source)
        self.assertEqual(caught.exception.code, code)
        if fragment:
            self.assertIn(fragment,caught.exception.message)
        return caught.exception

    def test_three_exact_instances_reuse_repeated_calls_and_keep_public_api(self):
        candidate=load(PACKET/'candidate.vive')
        concrete=load(PACKET/'concrete-control.vive')
        self.assertEqual(candidate.api(),concrete.api())
        generated={name:fn for name,fn in candidate.functions.items() if 'template_instance' in fn}
        self.assertEqual(len(generated),3)
        self.assertEqual({fn['template_instance']['argument'] for fn in generated.values()}, {'Count','Byte','Twin'})
        self.assertEqual(sorted(len(fn['template_instance']['requests']) for fn in generated.values()),[1,1,4])
        repeated=candidate.functions['run_repeated']['calls']
        self.assertEqual(len(repeated),1) # graph edges deduplicate; request sites do not
        self.assertEqual(len(generated[repeated[0]]['template_instance']['requests']),4)
        for calls in ('inline','shared'):
            text,_=export(candidate,'run_repeated',calls=calls)
            self.assertIn('surface_export',text)

    def test_same_bound_mixed_actuals_do_not_unify(self):
        self.refuses((PACKET/'mixed-actuals.vive').read_text(),'S_TYPE','incompatible contracts')

    def test_all_requested_bodies_are_checked_independent_of_call_order(self):
        original=(PACKET/'per-instance-literal.vive').read_text()
        self.refuses(original,'S_CONSTANT')
        lines=original.splitlines()
        changed='\n'.join(lines[:-2]+list(reversed(lines[-2:])))+'\n'
        self.refuses(changed,'S_CONSTANT')
        byte_only='\n'.join(line for line in lines if not line.startswith('pub run_count'))+'\n'
        self.assertEqual(self.checked(byte_only).functions['run_byte']['result'],'Byte')

    def test_numeric_kind_context_and_unmarked_monomorphism(self):
        import json
        cases=json.loads((PACKET/'CASES.json').read_text())
        expected={'Bool-kind-only':'S_TYPE','unresolved-literal-call':'S_INFERENCE',
                  'unmarked-monomorphic-unchanged':'S_TYPE'}
        for row in cases['isolated_negative_snippets']:
            if row['id']=='public-template':
                # Frozen S-INFER-003 refusal adopted separately by public schemes.
                continue
            with self.subTest(case=row['id']):self.refuses(row['source'],expected[row['id']])
        good='module inferred; pub domain Byte=0..255; pick[T](a:T,b:T)->T{return a;} pub run()->Byte{x:=pick(17,33);return x;}'
        self.assertEqual(self.checked(good).functions['run']['result'],'Byte')

    def test_nested_templates_and_private_wrapper_inference(self):
        source='''module composed; pub domain N=0..9;
        pick[T](a:T,b:T)->T { return a; }
        pair[U](a:U,b:U)->U { return pick(a,b); }
        helper(x)->N { return pair(x,0); }
        pub run(x:N)->N { return helper(x); }'''
        program=self.checked(source)
        self.assertEqual(program.functions['helper']['parameters'],[['x','N']])
        self.assertEqual(sum('template_instance' in fn for fn in program.functions.values()),2)

    def test_recursion_unused_and_nonscalar_body_refuse(self):
        self.refuses('module cycle; pub domain N=0..9; f[T](a:T)->T{return g(a);} g[U](a:U)->U{return f(a);} pub run(a:N)->N{return f(a);}',
                     'S_UNSUPPORTED','recursive')
        self.refuses('module unused; pub domain N=0..9; f[T](a:T)->T{return a;} pub run(a:N)->N{return a;}',
                     'S_INFERENCE','unused numeric template')
        self.refuses('module nonscalar; pub domain N=0..9; record R { item:N; } f[T](a:T)->T { value:=R(N(0)); return a; } pub run(a:N)->N{return f(a);}',
                     'S_UNSUPPORTED')
        self.refuses('module declared_effect; pub domain N=0..9; helper(a:N)->N !{spawn}{return a;} f[T](a:T)->T{return helper(a);} pub run(a:N)->N !{spawn}{return f(a);}',
                     'S_UNSUPPORTED','pure scalar Source')

    def test_instance_budget_is_checked_before_seventeenth_clone(self):
        def source(count):
            return 'module bounded; id[T](a:T)->T{return a;}\n'+''.join(
                f'pub domain N{i}=0..9; pub run{i}(a:N{i})->N{i}{{return id(a);}}\n' for i in range(count))
        program=self.checked(source(16))
        self.assertEqual(sum('template_instance' in fn for fn in program.functions.values()),16)
        self.refuses(source(17),'S_LIMIT','16 per template')


if __name__=='__main__':unittest.main()
