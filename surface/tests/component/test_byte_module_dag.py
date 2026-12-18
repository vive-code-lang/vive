"""Exercise byte and word views through shared imports and explicit providers."""
from pathlib import Path
import shutil
import tempfile
import unittest

from surface.tests.native import Diagnostic, request

HERE = Path(__file__).resolve().parents[1] / 'libraries/byte-module-dag'


class ByteModuleDAG(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)

    def write(self, name, text):
        path = self.root / name
        path.write_text(text)
        return path

    def routes(self, source, entry, providers=()):
        fields = dict(path=source, providerFiles=list(providers))
        yield dict(**fields, entry=entry)
        out = self.root / 'relocated'
        out.mkdir(exist_ok=True)
        row, = request('export-group', **fields, entries=[entry], bundle=True, outputDir=out)['entries']
        bundle = out / 'bundle.vive'
        bundle.write_text(row['core'])
        yield dict(path=bundle, entry=row['core_entry'])

    def test_shared_domain_and_both_calls_survive_relocation(self):
        source = HERE / 'diamond/source.vive'
        for client in self.routes(source, 'twice'):
            call = request('run', **client, inputs=['hex:fe09'])['observation']
            self.assertEqual(call, {'status': 'err', 'result': None, 'mutableBytes': [[255, 9]]})
            call = request('run', **client, inputs=['hex:fd09'])['observation']
            self.assertEqual(call, {'status': 'ok', 'result': 255, 'mutableBytes': [[255, 9]]})

    def test_rechecked_edges_use_the_selected_arm(self):
        diamond = self.root / 'diamond'
        shutil.copytree(HERE / 'diamond', diamond)
        source = diamond / 'source.vive'
        request('check', path=source)
        for file, before, after, reason in [
            ('source.vive', 'right.observe', 'left.observe', 'observe'),
            ('cell.vive', 'pub fn bump', 'fn bump', 'bump'),
            ('right.vive', 'cell.vive', 'missing.vive', 'missing.vive'),
            ('types.vive', 'pub domain Byte', 'domain Byte', 'Byte'),
        ]:
            with self.subTest(file=file, edit=after):
                path = diamond / file
                original = path.read_text()
                path.write_text(original.replace(before, after))
                try:
                    with self.assertRaisesRegex((Diagnostic, RuntimeError), reason):
                        request('check', path=source)
                finally:
                    path.write_text(original)

        # A cycle between files need not be a cycle between declarations.
        types = diamond / 'types.vive'
        types.write_text('import "cell.vive"\n' + types.read_text())
        call = request('run', path=source, entry='once', inputs=['hex:07'])
        self.assertEqual(call['observation']['result'], 8)

    def test_aliases_share_types_without_exposing_private_names(self):
        self.write('types.vive', 'pub record Cell value:word derive copy forget\ndomain Secret = 0..=7\n')
        self.write('left.vive', 'pub import "types.vive" (Cell as First)\n')
        self.write('right.vive', 'pub import "types.vive" (Cell as Second)\n')
        text = '''import "left.vive" as left
import "right.vive" as right
fn value(x:left.First):word => x.value
pub fn read(input:bytes):word => value(right.Second(word(input[0])))
'''
        source = self.write('root.vive', text)
        for client in self.routes(source, 'read'):
            self.assertEqual(request('run', **client, inputs=['hex:76'])['observation']['result'], 118)
        with self.assertRaisesRegex(Diagnostic, 'Secret'):
            request('check', path=source, source=text + 'fn leak(x:left.Secret):word => word(x)\n')

    def test_selected_apis_follow_exposed_fields_and_nominal_arguments(self):
        types = self.write('types.vive', '''pub domain Number = -5..=9
pub domain Octet = u8
pub domain Wide = 0..=18446744073709551615
pub record Box<T> item:T derive copy forget
pub variant Choice = No | Yes value:Box<Number> derive copy forget
pub opaque record State hidden:Wide read visible:Octet
pub fn nested(x:Choice):Choice => x
pub fn visible(x:State):word => word(x.visible)
pub fn tagged<T>(item:T, tag:Wide):word => word(tag)
''')
        root = self.write('root.vive', '''pub import "types.vive" (Number as Day, Octet, nested, visible)
''')
        expected = {'nested': {'Day': {'bounds': [-5, 9]}}, 'visible': {'Octet': {'storage': 'u8'}}}
        group = request('export-group', path=root, entries=list(expected), bundle=True)
        for entry in group['entries']:
            api = request('api', path=root, entry=entry['entry'])
            self.assertEqual(api['domains'], expected[entry['entry']])
            self.assertEqual(entry['api'], api)
        all_types = request('api', path=types)['domains']
        self.assertEqual(all_types['Wide']['bounds'], [0, '18446744073709551615'])
        self.assertEqual(request('api', path=types, entry='tagged')['domains'], {'Wide': all_types['Wide']})

    def test_api_keeps_caller_modes_defaults_and_returned_input_names(self):
        code = '''signature Input take x:word n:word=0x123456789abcdef
pub fn bump(..a:Input) -> a.x => a.x +% a.n
pub fn echo(value:word):word => value
'''
        worker = self.write('worker.vive', code)
        root = self.write('root.vive', 'pub import "worker.vive" (bump as step, echo)\n')
        old = {name: request('api', path=root, entry=name) for name in ('step', 'echo')}
        step, = old['step']['functions']
        self.assertEqual(step['logical'], dict(take=['a.x'], success=['a.x'], failure=[],
                                               defaults={'a.n': str(0x123456789abcdef)}))
        worker.write_text(code.replace('abcdef', 'abcdee').replace('echo(value', 'echo(edit value'))
        group = request('export-group', path=root, entries=['step', 'echo'], bundle=True)
        for entry in group['entries']:
            self.assertNotEqual(entry['api']['fingerprint'], old[entry['entry']]['fingerprint'])

    def test_unselected_import_needs_a_public_provider(self):
        leaf = self.write('leaf.vive', '''import proc byte_equal
pub fn head(a:bytes):word => word(a[0])
''')
        root = self.write('client.vive', 'pub import "leaf.vive" (head)\n')
        with self.assertRaisesRegex(Diagnostic, 'byte_equal') as missing:
            request('check', path=root)
        self.assertEqual(missing.exception.code, 'S_IMPORT')
        self.assertEqual(missing.exception.token.source, str(leaf.resolve()))
        fields = dict(path=root, providerFiles=['std.byte_order'])
        self.assertEqual(request('run', **fields, entry='head', inputs=['hex:42'])['observation']['result'], 66)
        with self.assertRaisesRegex(Diagnostic, 'byte_equal'):
            request('signature', **fields, entry='byte_equal')
        leaf.write_text(leaf.read_text().replace('byte_equal', 'byte_compare_prefix'))
        with self.assertRaisesRegex(Diagnostic, 'byte_compare_prefix'):
            request('check', **fields)

    def test_independent_provider_bindings_and_the_sdk_share_order(self):
        self.write('leaf.vive', '''import proc byte_equal
pub fn same(a b:bytes) -> equal:bool
  invoke byte_equal a b equal ?
''')
        self.write('order.vive', '''import proc byte_compare
pub fn compare(a b:bytes) -> order:word
  invoke byte_compare a b order ?
''')
        source = self.write('client.vive', '''import "leaf.vive" (same)
import "order.vive" (compare)
import std.bytes as raw
pub fn check(a b:bytes, first last:word) -> eq:word order:word direct:word
  using window := a[first..last]
  return word(same(window, b)), compare(window, b), word(raw.equal(window, b))
''')
        for client in self.routes(source, 'check', ['std.byte_order']):
            for stop, result in [(3, [1, 1, 1]), (2, [0, 0, 0]), (4, None)]:
                call = request('run', **client, inputs=['hex:aa0102', 'hex:0102', 1, stop])
                self.assertEqual(call['observation']['result'], result)

    def test_replacement_provider_cannot_write_a_readonly_input(self):
        source = self.write('client.vive', '''import proc compare
pub fn order(a b:bytes) -> result:word
  invoke compare a b result ?
''')
        provider = self.write('provider.vive', '''pub fn compare(edit a:mutbytes, b:bytes):word
  a[0] = b[0]
  return 1
''')
        with self.assertRaisesRegex(Diagnostic, 'mutbytes'):
            request('check', path=source, providerFiles=[str(provider)])

    def test_word_windows_remain_relative_through_multiple_providers(self):
        for name in ('lower', 'upper'):
            self.write(name + '.vive', f'''import proc {name}_bound
pub fn {name}(data:span, key:word) -> pos:word
  invoke {name}_bound data key pos ?
''')
        source = self.write('words.vive', '''import "lower.vive" (lower)
import "upper.vive" (upper)
pub fn bounds(data:span, first last key:word) -> lo:word hi:word
  return lower(data[first..last], key), upper(data[first..last], key)
''')
        for client in self.routes(source, 'bounds', ['std.search']):
            for first, stop, result in [(1, 4, [1, 3]), (2, 2, [0, 0]), (0, 6, None), (3, 2, None)]:
                call = request('run', **client, inputs=['span:0,2,3,3,9', first, stop, 3])
                self.assertEqual(call['observation']['result'], result)


if __name__ == '__main__':
    unittest.main()
