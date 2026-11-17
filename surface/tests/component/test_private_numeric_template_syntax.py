"""Private numeric headers are parsed syntax only until instance elaboration exists."""
from pathlib import Path
import tempfile
import unittest

from surface.tests.native import Diagnostic, load, parse


CANDIDATE = """module numeric_templates;
max[T](a:T,b:T)->T {
  if a > b { return a; } else { return b; }
}
"""


class PrivateNumericTemplateSyntax(unittest.TestCase):
    def test_one_lexical_binder_preserves_authored_header_and_body_sites(self):
        node, = parse(CANDIDATE, path='template.vive')['declarations']
        self.assertEqual(node['type_parameters'], [{'text':'T','line':2,'column':5}])
        self.assertEqual(node['name'], {'text':'max','line':2,'column':1})
        self.assertFalse(node['public'])
        self.assertEqual([(p['name']['text'],p['mode'],p['type']['name']['text']) for p in node['params']],
                         [('a','value','T'),('b','value','T')])
        self.assertEqual(node['result']['name']['text'], 'T')
        self.assertIsNone(node['effects'])
        self.assertEqual(node['exits'], [])
        self.assertEqual(node['body']['kind'], 'statements')
        self.assertEqual(node['body']['statements'][0]['kind'], 'branch')
        self.assertEqual([(t['text'],t['line'],t['column']) for t in node['bodySpan']],
                         [('{',2,20),('}',4,1)])
        for edge in ('yes','no'):
            # These are the exact ordinary arm returns, not cloned/lowered AST.
            self.assertEqual(node['body']['statements'][0][edge][0]['kind'], 'ret')

    def test_ordinary_function_json_does_not_gain_an_empty_template_field(self):
        text = 'module ordinary; domain N=0..9; f(a:N,b:N)->N { return a; }'
        node = parse(text)['declarations'][-1]
        self.assertEqual(set(node), {'kind','name','public','span','bodySpan',
                                     'params','result','effects','exits','body'})
        self.assertNotIn('type_parameters', node)
        self.assertEqual(node['result']['name']['text'], 'N')

    def test_phase_a_refuses_execution_even_when_domain_t_would_capture_binder(self):
        # A lexical binder is neither an unknown global type nor an actual
        # domainT. Both paths must reach the same fail-closed environment guard.
        for extra in ('', 'domain T=0..1;\n'):
            source = CANDIDATE.replace('max[T]', extra+'max[T]',1)
            source = source.replace('module numeric_templates;',
                                    'module numeric_templates;\nimport domain_source;',1)
            source = source.replace('if a > b', 'snapshot:T := T(0);\n  if a > b',1)
            with tempfile.TemporaryDirectory() as directory:
                path = Path(directory)/'template.vive'
                (Path(directory)/'domain_source.vive').write_text(
                    'module domain_source; pub domain Marker=0..1;')
                path.write_text(source)
                with self.subTest(extra=extra), self.assertRaises(Diagnostic) as caught:
                    load(path)
                self.assertEqual(caught.exception.code, 'S_UNSUPPORTED')
                self.assertEqual(caught.exception.message, 'numeric template instantiation is not implemented')
                line = next(i for i,value in enumerate(source.splitlines(),1) if value.startswith('max[T]'))
                self.assertEqual((caught.exception.token.line,caught.exception.token.column), (line,5))

    def test_unsupported_header_shapes_do_not_gain_template_permission(self):
        for signature, suffix in [
            ('pub max[T](a:T,b:T)->T', '{ return a; }'),
            ('max[T,U](a:T,b:T)->T', '{ return a; }'),
            ('max[T](a,b:T)->T', '{ return a; }'),
            ('max[T](a:N,b:T)->T', '{ return b; }'),
            ('max[T](edit a:T,b:T)->T', '{ return b; }'),
            ('max[T](take a:T,b:T)->T', '{ return b; }'),
            ('max[T](view a:T,b:T)->T', '{ return b; }'),
            ('max[T](a:T,b:T)->N', '{ return a; }'),
            ('max[T](a:T,b:T)->Result[T,T]', '{ return Ok(a); }'),
            ('max[T](a:T,b:T)->T !{}', '{ return a; }'),
            ('max[T](a:T,b:T)->T !{spawn}', '{ return a; }'),
            ('max[T](a:T,b:T)->T', ';'),
            ('max[T](a:T,b:T)->T', '= external;'),
        ]:
            with self.subTest(signature=signature,suffix=suffix), self.assertRaises(Diagnostic) as caught:
                parse('module numeric_templates; domain N=0..9; '+signature+' '+suffix)
            self.assertEqual(caught.exception.code, 'S_UNSUPPORTED')


if __name__ == '__main__':
    unittest.main()
