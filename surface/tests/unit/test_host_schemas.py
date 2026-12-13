"""Read borrowed host schemas through the same source interface as their callers."""
from pathlib import Path
import tempfile
import unittest

from surface.tools.native_frontend import Diagnostic, request


class HostSchemas(unittest.TestCase):
    def test_recursive_views_survive_core_export(self):
        source = """pub host Leaf parent:Root
pub host Root
  text:str ready:bool count:word
  leaf:Leaf texts:str[] children:Root[]
pub fn inspect(val root:Root):word
  child := root.children[0]?
  name := child.texts[0]?
  guard child.ready, name == root.text
  return child.leaf.parent.count
"""
        emitted = request('emit-core-export', path='<source>', source=source, entry='inspect')
        request('check', path='<source>', source=emitted['core'])

    def test_schema_requires_distinct_fields_and_declared_host_types(self):
        for declaration, message in (
            ('host Row n:word n:bool', 'duplicate record field'),
            ('host Row<T> item:T', 'no type parameters'),
            ('host Row items:Missing[]', "unknown record 'Missing'"),
            ('record Item n:word\nhost Row item:Item', 'host fields'),
            ('host Row item:owner', 'host fields'),
            ('host Row item:&word', 'host fields'),
            ('host Row items:word[4]', 'host fields'),
            ('host Row n:word\ndomain Row = 0..=9', 'both a record and an alias'),
        ):
            with self.subTest(declaration=declaration), self.assertRaisesRegex(Diagnostic, message):
                request('check', path='<source>', source=declaration)

    def test_view_cannot_escape_or_mutate_the_host(self):
        for use, message in (
            ('record Held point:Point', 'cannot be stored'),
            ('variant Held = Empty | Borrowed point:Point', 'cannot be stored'),
            ('fn escape(point:Point):Point => point', 'must remain live on both exits'),
            ('fn write(edit point:Point)\n  point.n = 42', 'read-only host data'),
        ):
            with self.subTest(use=use), self.assertRaisesRegex(Diagnostic, message):
                request('check', path='<source>', source='pub host Point n:word\n' + use)

    def test_qualified_name_selects_host_schema_or_ordinary_type(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root/'order.vive').write_text("""pub host Order conditions:Condition[]
host Condition fields:str[] desc:bool
pub domain N = 0..=9
pub variant Reply = Err | Ok value:N derive copy forget
pub fn choose(value:N):Reply => Reply.Ok(value)
""")
            path = str(root/'client.vive')
            source = """import "order.vive" as host
domain Order = 0..=9
pub fn count(val input:host.Order, scalar:Order):word
  cond := input.conditions[0]?
  guard cond.desc
  return cond.fields.len +% word(scalar)
pub fn ordinary(value:host.N):host.Reply => host.choose(value)?
"""
            signature, = request('signature', path=path, source=source, entry='count')['signatures']
            self.assertEqual([p['type'] for p in signature['parameters']], ['host.Order', 'Order'])
            result = request('run', path=path, source=source, entry='ordinary', inputs=[7])
            self.assertEqual(result['observation']['result'], {'tag': 'Ok', 'payload': [7]})
            emitted = request('emit-core-export', path=path, source=source, entry='count', outputDir=tmp)
            request('check', path=str(root/'export.vive'), source=emitted['core'])
            with self.assertRaisesRegex(Diagnostic, r'host\.Condition'):
                request('check', path=path, source=source + 'fn hidden(value:host.Condition):word => 0\n')

    def test_host_can_name_a_domain_or_function(self):
        for source in ('domain host = 0..=9\npub fn run(x:host):host => x',
                       'fn host(x:word):word => x\npub fn run(x:word):word => host(x)?'):
            with self.subTest(source=source):
                observed = request('run', path='<source>', source=source, entry='run', inputs=[8])
                self.assertEqual(observed['observation']['result'], 8)
