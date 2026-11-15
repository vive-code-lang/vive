"""Frontend contract and inference regressions independent of the code generator."""
import sys
import unittest
from pathlib import Path

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'experiments'))
from compiler import compile_source,Diagnostic


class NumericDomains(unittest.TestCase):
    def test_branch_and_loop_bindings_cannot_escape(self):
        head = 'domain A=0..20; pub fn f(n:A)->A{'
        for body in ['if true{let inner=n;}return inner;',
                     'while n>0{let inner=n;}return inner;']:
            with self.subTest(body=body), self.assertRaises(Diagnostic) as caught:
                compile_source(head + body + '}')
            self.assertEqual(caught.exception.code, 'E0101')

    def test_sibling_locals_and_outer_assignment_remain_valid(self):
        compile_source('domain A=0..20; pub fn f(n:A)->A{var out=n;'
                       'if n>0{let inner=n;out=inner;}else{let inner=A(0);out=inner;}'
                       'while out>0{let inner=out;out=inner-1;}return out;}')

    def test_nested_shadowing_stays_refused(self):
        for block in ['if true', 'while n>0']:
            with self.subTest(block=block), self.assertRaises(Diagnostic) as caught:
                compile_source('domain A=0..20; pub fn f(n:A)->A{let outer=n;'
                               + block + '{let outer=n;}return outer;}')
            self.assertEqual(caught.exception.code, 'E0104')

    def test_context_infers_helper_and_loop_state(self):
        program=compile_source((ROOT/'examples/domains/kernel.vive').read_text())
        functions={f['name']:f for f in program.manifest['functions']}
        self.assertEqual(functions['square']['parameters'][0]['contract'],'Total')
        self.assertTrue(functions['square']['parameters'][0]['inferred'])
        self.assertEqual(functions['kernel']['locals'],[{'name':'i','contract':'Count'},{'name':'total','contract':'Total'}])
        self.assertEqual(program.public_exports,['kernel'])

    def test_interface_hash_tracks_contract_not_private_body(self):
        base='domain A=0..20; fn helper(n){return n+1;} pub fn kernel(n:A)->A{return helper(n);}'
        fingerprint=lambda s:compile_source(s).manifest['interface_fingerprint']
        self.assertEqual(fingerprint(base),fingerprint(base.replace('n+1','n+2')))
        self.assertNotEqual(fingerprint(base),fingerprint(base.replace('0..20','0..21')))
        self.assertEqual(fingerprint(base),fingerprint('domain Unused=0..5; '+base))

    def test_public_declaration_order_does_not_change_interface(self):
        domain='domain A=0..20; '
        a='pub fn first(n:A)->A{return n;} '
        b='pub fn second(n:A)->A{return n;} '
        self.assertEqual(compile_source(domain+a+b).manifest['interface_fingerprint'],compile_source(domain+b+a).manifest['interface_fingerprint'])

    def test_direct_comparison_and_increment_literals_are_not_domain_values(self):
        compile_source('domain A=5..20; pub fn kernel(n:A)->A{if n<100{return n+1;}return n;}')

    def test_signed_minimum_contract_and_literal(self):
        compile_source('domain A=-9223372036854775808..9223372036854775807; pub fn kernel(n:A)->A{return -9223372036854775808;}')

    def test_constructor_supplies_context_to_literal_and_constant_helper(self):
        compile_source('domain A=0..20; pub fn kernel(n:A)->A{let x=A(1+2);return x+A(zero());} fn zero(){return 0;}')

    def test_forward_conversion_does_not_constrain_known_source_domain(self):
        head='domain A=0..20; domain B=0..100; '
        public='pub fn kernel(n:B)->A{return A(identity(n));} '
        private='fn identity(n){return n;} '
        for text in [head+public+private,head+private+public]:
            api=compile_source(text).manifest
            identity=next(f for f in api['functions'] if f['name']=='identity')
            self.assertEqual(identity['result'],'B')

    def test_ambiguous_constructor_context_requires_annotation(self):
        text='domain A=0..20; domain B=0..30; pub fn a(n:A)->A{return A(zero());} pub fn b(n:B)->B{return B(zero());} fn zero(){return 0;}'
        with self.assertRaises(Diagnostic) as raised:compile_source(text)
        self.assertEqual(raised.exception.code,'E0302')

    def test_forward_call_and_mutual_recursion_constraints(self):
        compile_source('domain A=0..20; pub fn kernel(n:A)->A{return odd(n);} fn odd(n){if n==0{return n;}return even(n-1);} fn even(n){return odd(n);}')

    def test_diagnostics(self):
        cases=[
            ('domain A=4..3; pub fn f(n:A)->A{return n;}','E0300'),
            ('domain A=0..9223372036854775808; pub fn f(n:A)->A{return n;}','E0300'),
            ('domain A=0..3; domain A=0..3; pub fn f(n:A)->A{return n;}','E0300'),
            ('domain A=0..3; pub fn f(n)->A{return n;}','E0301'),
            ('domain A=0..3; pub fn f(n:A){return n;}','E0301'),
            ('domain A=0..3; fn unused(n){return n;} pub fn f(n:A)->A{return n;}','E0302'),
            ('domain A=0..3; domain B=0..3; pub fn f(a:A,b:B)->A{return a+b;}','E0303'),
            ('domain A=0..3; pub fn f(n:A)->A{return 4;}','E0304'),
            ('domain A=0..3; fn g(n){return n;} pub fn f(n:A)->A{return g(4);}','E0304'),
            ('domain A=0..3; pub fn f(n:A)->A{return A(4);}','E0304'),
            ('domain A=0..3; pub fn f(n:A)->A{let x:A=4;return n;}','E0304'),
            ('domain A=0..3; pub fn f(n:A)->A{return wrapping_add(n,1);}','E0308'),
            ('domain A=0..3; pub fn f(n:A)->A{return A(true);}','E0102'),
            ('domain A=0..3; pub fn f(n:A)->A{if n{return n;}return n;}','E0102'),
            ('domain A=0..3; pub fn f(n:A)->A{return missing(n);}','E0101'),
            ('domain A=0..3; pub fn f(n:A)->A{return A(n,n);}','E0106'),
            ('domain A=0..3; pub fn f(n:A)->A{let x=n;x=n+1;return x;}','E0103'),
            ('domain A=0..3; pub fn f(n:A,n:A)->A{return n;}','E0104'),
            ('domain A=0..3; pub fn f(n:A)->A{if n>0{return n;}}','E0105'),
            ('domain A=0..3; pub fn f(n:A)->A{return n;return n;}','E0108'),
        ]
        for source,code in cases:
            with self.subTest(code=code,source=source):
                with self.assertRaises(Diagnostic) as raised:compile_source(source)
                self.assertEqual(raised.exception.code,code)

    def test_unicode_comment_byte_offset(self):
        source='// cafe\u0301\n pub fn kernel(n:i64)->i64{return @;}'
        with self.assertRaises(Diagnostic) as raised:compile_source(source)
        self.assertEqual(raised.exception.offset,len(source[:source.index('@')].encode()))


if __name__=='__main__':unittest.main()
