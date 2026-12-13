"""Check imported scalar-record snapshots and their public declaration shapes."""
import json
from pathlib import Path
import tempfile
import unittest

from surface.tests.fixtures.records import check_snapshots
from surface.tools import context
from surface.tools.native_frontend import Diagnostic, request

PACKET = Path(__file__).resolve().parents[1] / 'records/public/CASES.json'

SHAPES = """module shapes
pub domain Wide = 0..=63
pub domain Count = 0..=17
pub record Pair left:Count ready:bool derive copy forget
pub record Bundle item:Pair bonus:Count derive copy forget
record Hidden value:Count derive copy forget
arithmetic trap
pub fn make(n:Wide, flag:bool):Pair => Pair(Count(n), flag)
pub fn copy(val value:Pair):Pair
  saved := value
  value = Pair(0, false)
  return saved
pub fn wrap(value:Pair):Bundle => Bundle(value, 1)
pub fn unwrap(value:Bundle):Pair => value.item
fn hidden(value:Pair):Pair => value
"""
IMPORTED = """module application
import shapes as sh
pub fn run [trap](n:sh.Wide, flag:bool):sh.Wide
  original := sh.Pair(sh.Count(n), flag)
  saved := sh.copy(original)?
  original = sh.Pair(0, false)
  nested := sh.wrap(saved)?
  projected := nested.item
  nested = sh.Bundle(sh.Pair(0, false), 0)
  returned := sh.unwrap(sh.Bundle(projected, 1))?
  if returned.ready return sh.Wide(returned.left) + 1
  return sh.Wide(returned.left)
"""
DIRECT = """module application
import shapes as sh
pub fn run [trap](n:sh.Wide, flag:bool):sh.Wide
  value := sh.make(n, flag)?
  first := sh.copy(value)?.left
  second := sh.wrap(value)?.item.left
  if first != second return 0
  if flag return sh.Wide(first) + 1
  return sh.Wide(second)
"""


def fields(reply):
    return {row['name']: [(f['name'], f['ty'].get('name', f['ty']['kind'])) for f in row['fields']]
            for row in reply.get('nominals', [])}


class PublicRecords(unittest.TestCase):
    def setUp(self):
        self.packet = json.loads(PACKET.read_text())
        root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.shapes = root / 'shapes.vive'
        self.shapes.write_text(SHAPES)
        self.source = root / 'source.vive'
        self.source.write_text(IMPORTED)

    def test_copies_and_direct_projections_preserve_the_scalar_histories(self):
        grouped = DIRECT.replace('sh.copy(value)?.left', '(value).left')
        cases = self.packet['behaviors']
        for name, source in [('copied', IMPORTED), ('direct', DIRECT), ('grouped', grouped)]:
            with self.subTest(form=name):
                self.source.write_text(source)
                for row in cases:
                    n, flag = row['inputs']
                    actual = request('run', path=self.source, entry='run', inputs=[n, bool(flag)])['observation']
                    expected = row['expected']
                    self.assertEqual(actual['status'], 'trap' if expected['status'] == 'trap' else 'ok', row['id'])
                    self.assertEqual(actual.get('result'), expected['value'], row['id'])
                check_snapshots(self, self.source, cases, self.packet['abi']['sentinel'])

    def test_public_helpers_accept_and_return_nested_values(self):
        pair = {'left': 7, 'ready': True}
        bundle = {'item': pair, 'bonus': 1}
        for name, args, value in [('make', [7, True], pair), ('copy', [pair], pair),
                                  ('wrap', [pair], bundle), ('unwrap', [bundle], pair)]:
            with self.subTest(entry=name):
                actual = request('run', path=self.shapes, entry=name, inputs=args)['observation']
                self.assertEqual(actual, {'status': 'ok', 'result': value})

    def test_selected_shapes_and_domains_follow_visible_names(self):
        expected = self.packet['selected_source_api']['wrap']['records']
        for prefix, view in [('', request('api', path=self.shapes, entry='wrap')),
                             ('', context.inspect(self.shapes, 'wrap')),
                             ('sh.', context.inspect(self.source, 'run', dependencies=True))]:
            def visible(name):
                return 'bool' if name == 'Bool' else prefix + name.removeprefix('shapes.')
            self.assertEqual(fields(view), {visible(n): [(field, visible(ty)) for field, ty in fs]
                                            for n, fs in expected.items()})
            self.assertEqual(view['domains'][prefix + 'Count']['bounds'], [0, 17])
        api = request('api', path=self.source, entry='run')
        self.assertFalse(fields(api))
        self.assertEqual(api['domains'], {'shapes.Wide': {'bounds': [0, 63]}})

    def test_imports_cannot_select_private_names(self):
        for private, source in [('Count', SHAPES.replace('pub domain Count', 'domain Count')),
                                ('Pair', SHAPES.replace('pub record Pair', 'record Pair')),
                                ('Hidden', SHAPES + 'pub fn raw(n:Count):Hidden => Hidden(n)\n'),
                                ('hidden', SHAPES)]:
            with self.subTest(name=private):
                self.shapes.write_text(source)
                with self.assertRaisesRegex(Diagnostic, f"does not export '{private}'"):
                    request('check', path=self.source, source=f'import shapes ({private})\npub fn run():word => 1')

    def test_equal_fields_do_not_make_a_foreign_record_interchangeable(self):
        self.source.with_name('other.vive').write_text(
            'import shapes (Count)\npub record Pair left:Count ready:bool derive copy forget\n')
        source = IMPORTED.replace('import shapes as sh', 'import shapes as sh\nimport other')
        source = source.replace('original := sh.Pair', 'original := other.Pair')
        with self.assertRaisesRegex(Diagnostic, 'sh.Pair.*other.Pair'):
            request('check', path=self.source, source=source)
