"""Exercise spacing in a checked package with both file and package imports."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from surface.tests.native import request
from surface.tools import format_preview

ROOT = Path(__file__).resolve().parents[3]
MANIFEST = '''[package]
language="1"
name="app"
version="1"

[[module]]
name="lib"
sources=["lib.vive"]

[dependencies]
leaf="leaf"
'''
ORIGINAL = b'''module lib
import "pair.vive" ( pair )
import leaf ( inc )
pub fn compute( x:word ):word
  base:=inc( x ) # leave (a,b)
  return pair( x ,base )
'''
EXPECTED = b'''module lib
import "pair.vive" (pair)
import leaf (inc)
pub fn compute(x:word):word
  base := inc(x) # leave (a,b)
  return pair(x, base)
'''


class PackagePreview(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve(strict=True) / 'app'
        self.leaf = self.root / 'leaf'
        self.leaf.mkdir(parents=True)
        self.manifest = self.root / 'vive.toml'
        self.manifest.write_text(MANIFEST)
        self.source = self.root / 'lib.vive'
        self.source.write_bytes(ORIGINAL)
        self.sibling = self.root / 'pair.vive'
        self.sibling.write_bytes(b'pub fn pair( a b:word ):word => a + b\n')
        (self.leaf / 'vive.toml').write_text('[package]\nlanguage="1"\nname="leaf"\nversion="1"\n')
        (self.leaf / 'lib.vive').write_text('pub fn inc(x:word):word => x + 1\n')

    def command(self):
        return subprocess.run([sys.executable, '-B', '-m', 'surface.tools.format_preview',
                               '--package', self.root, self.source], cwd=ROOT, capture_output=True)

    def test_cli_preserves_package_and_reaches_fixed_point(self):
        # An unrelated broken link should never be followed to stage the project.
        (self.root / 'unrelated').symlink_to('missing')

        def contents():
            return {p: (p.lstat().st_ctime_ns, p.read_bytes() if p.is_file() else None)
                    for p in self.root.rglob('*')}

        before = contents()
        result = self.command()
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout, EXPECTED)
        self.assertEqual(contents(), before)
        self.source.write_bytes(result.stdout)
        self.assertEqual(format_preview.preview(self.source, package=self.root), EXPECTED)
        self.assertEqual(format_preview.preview(self.sibling, package=self.root),
                         b'pub fn pair(a b:word):word => a + b\n')

    def assert_program(self, source, expected, cases):
        original = source.encode()
        self.source.write_bytes(original)
        formatted = format_preview.preview(self.source, self.root)
        self.assertEqual(formatted, expected.encode())
        self.assertEqual(self.source.read_bytes(), original)
        for version, text in (('original', source), ('formatted', formatted.decode())):
            for entry, inputs, observation in cases:
                with self.subTest(version=version, entry=entry, inputs=inputs):
                    run = request('run', path=self.source, source=text, entry=entry, inputs=inputs)
                    self.assertEqual(run['observation'], observation)
        self.source.write_bytes(formatted)
        self.assertEqual(format_preview.preview(self.source), formatted)

    def test_grouped_initializer_forwarding_and_named_override(self):
        source = '''fn sum( n:word ,k:word=3 ):word => n +% k
pub fn grouped( ):word => sum( ( ..0 ) )
pub fn filled( ):word => sum( ..0 )
pub fn forward( n k:word ):word => sum( .. )
pub fn supplied( n k:word ):word => sum( .. ,k: k )
pub fn override( n k:word ):word => sum( .. ,k: n )
'''
        expected = '''fn sum(n:word, k:word=3):word => n +% k
pub fn grouped():word => sum((..0))
pub fn filled():word => sum(..0)
pub fn forward(n k:word):word => sum(..)
pub fn supplied(n k:word):word => sum(.., k: k)
pub fn override(n k:word):word => sum(.., k: n)
'''
        self.assert_program(source, expected, [
            ('grouped', [], dict(status='ok', result=3)),
            ('filled', [], dict(status='ok', result=0)),
            # Plain forwarding fills required positions, not the defaulted k.
            ('forward', [4, 19], dict(status='ok', result=7)),
            ('supplied', [4, 19], dict(status='ok', result=23)),
            ('override', [4, 19], dict(status='ok', result=8)),
        ])

    def test_width_and_refusal_edges(self):
        source = '''pub fn narrow( n:u8 ):word => word( u8( n ) +% 1 )
pub fn wide( n:u8 ):word => word( u16( n ) +% 1 )
pub fn check( mode:word ):word
  on fail return 99
  if mode == 0
    fail
  guard mode == 1
  return 7
'''
        expected = '''pub fn narrow(n:u8):word => word(u8(n) +% 1)
pub fn wide(n:u8):word => word(u16(n) +% 1)
pub fn check(mode:word):word
  on fail return 99
  if mode == 0
    fail
  guard mode == 1
  return 7
'''
        self.assert_program(source, expected, [
            ('narrow', [255], dict(status='ok', result=0)),
            ('wide', [255], dict(status='ok', result=256)),
            ('check', [0], dict(status='err', result=None)),
            ('check', [1], dict(status='ok', result=7)),
            ('check', [2], dict(status='ok', result=99)),
        ])

    def test_negative_cells_and_subtraction(self):
        source = '''pub fn probe( x:i8 ):word
  flat:=word( x in [ 5 -2 ] )
  extended:=word( x in [ 5 ,-2,9 ] )
  grouped:=word( x in [ ( 5 - 2 ) ,9 ] )
  tight:=word( x in [ 5-2 ,9 ] )
  return 1000 *% flat +% 100 *% extended +% 10 *% grouped +% tight
'''
        expected = '''pub fn probe(x:i8):word
  flat := word(x in [5 -2])
  extended := word(x in [5, -2, 9])
  grouped := word(x in [(5 - 2), 9])
  tight := word(x in [5-2, 9])
  return 1000 *% flat +% 100 *% extended +% 10 *% grouped +% tight
'''
        self.assert_program(source, expected, [
            ('probe', [x], dict(status='ok', result=value))
            for x, value in ((5, 1100), (-2, 1100), (3, 11), (9, 111), (0, 0))
        ])

    def test_quoted_template_collection_and_contextual_name(self):
        source = '''static table `Fees-1`
  fee
fn fee( ):word => 7
family Pick( name ,amounts )
  static for key in amounts
    pub fn {name}( ):word => {key}( )
instantiate Pick( selected ,`Fees-1` )
pub fn named( text `view` pattern:word ):word => `view`
pub fn borrowed( text:word ,view pattern:word ):word => pattern
'''
        expected = '''static table `Fees-1`
  fee
fn fee():word => 7
family Pick(name, amounts)
  static for key in amounts
    pub fn {name}():word => {key}()
instantiate Pick(selected, `Fees-1`)
pub fn named(text `view` pattern:word):word => `view`
pub fn borrowed(text:word, view pattern:word):word => pattern
'''
        self.assert_program(source, expected, [
            ('selected', [], dict(status='ok', result=7)),
            ('named', [11, 22, 33], dict(status='ok', result=22)),
            ('borrowed', [11, 33], dict(status='ok', result=33)),
        ])

    def test_fragment_place_captures_index_but_syntax_reads_it_later(self):
        for mode, written in (('place', [7, 2]), ('syntax', [1, 7])):
            source = f'''fragment Put( {mode} dst ,place i )
  i = 1
  dst = 7
pub fn probe( edit data:mutbytes ):word
  index:=0
  expand Put( data[ index ] ,index )
  return 0
'''
            expected = f'''fragment Put({mode} dst, place i)
  i = 1
  dst = 7
pub fn probe(edit data:mutbytes):word
  index := 0
  expand Put(data[index], index)
  return 0
'''
            with self.subTest(mode=mode):
                self.assert_program(source, expected, [
                    ('probe', ['hex:0102'], dict(status='ok', result=0, mutableBytes=[written])),
                ])

    def test_forwarded_owner_moves_through_both_fragments(self):
        source = '''fn parcel( x:word ) -> item:owner
  owner.from item x 3 ?
fragment Consume( item ,place dst )
  using item
  dst = item[ 0 ] +% item[ 1 ]
fragment Forward( place dst ,block )
  expand Consume( move block ,dst )
pub fn probe( x:word ):word
  let cost:word
  pkg:=parcel( x )
  expand Forward( cost ,move pkg )
  return cost
'''
        expected = '''fn parcel(x:word) -> item:owner
  owner.from item x 3 ?
fragment Consume(item, place dst)
  using item
  dst = item[0] +% item[1]
fragment Forward(place dst, block)
  expand Consume(move block, dst)
pub fn probe(x:word):word
  let cost:word
  pkg := parcel(x)
  expand Forward(cost, move pkg)
  return cost
'''
        self.assert_program(source, expected, [('probe', [70], dict(status='ok', result=73))])
        self.source.write_text(source.replace('move pkg', 'pkg'))
        with self.assertRaisesRegex(ValueError, 'does not permit copying'):
            format_preview.preview(self.source, self.root)

    def test_trivia_around_operands_keeps_physical_rows(self):
        source = ('pub fn probe( ):word\r\n'
                  '\t# leave( x,y )\r\n  \r\n'
                  '  data:=b"#( a,b )"  // a:=b\r\n'
                  '  return word( /* keep( 1,2 ) */ data.len )')
        expected = ('pub fn probe():word\r\n'
                    '\t# leave( x,y )\r\n  \r\n'
                    '  data := b"#( a,b )"  // a:=b\r\n'
                    '  return word( /* keep( 1,2 ) */ data.len)')
        self.assert_program(source, expected, [('probe', [], dict(status='ok', result=8))])

    def test_invalid_input_has_an_authored_site_and_no_preview(self):
        cases = [
            ('pub fn probe(x:i8):bool\n  return x in [5 -2, 9]', '-', 'ambiguous set member'),
            ('pub fn probe():word\n \treturn 7', '\t', 'spaces, not tabs'),
            ('pub fn probe(text view pattern:word):word => text', 'view', "ambiguous 'view'"),
        ]
        for program, token, reason in cases:
            source = '# keep this line\n\n' + program + '\n'
            before = source[:source.index(token)]
            line = before.count('\n') + 1
            column = len(before.rsplit('\n', 1)[-1]) + 1
            with self.subTest(program=program):
                self.source.write_bytes(source.encode())
                result = self.command()
                self.assertEqual((result.returncode, result.stdout), (2, b''), result.stderr)
                self.assertIn(f'lib.vive:{line}:{column}: S_SYNTAX'.encode(), result.stderr)
                self.assertIn(reason.encode(), result.stderr)
                self.assertEqual(self.source.read_bytes(), source.encode())

    def test_standalone_lexical_errors_point_into_the_original(self):
        for row, token, reason in [('import leaf (inc)', 'import', '--package ROOT'),
                                   ('  data:="unfinished', '"', 'unrecognized token')]:
            with self.subTest(row=row):
                self.source.write_text('# header\n' + row + '\n')
                with self.assertRaises(ValueError) as caught:
                    format_preview.preview(self.source)
                self.assertIn(f'{self.source}:2:{row.index(token) + 1}:', str(caught.exception))
                self.assertIn(reason, str(caught.exception))

    def test_standard_module_stays_in_the_sdk(self):
        self.manifest.write_text(MANIFEST + 'std = { modules = "ascii_digits" }\n')
        self.source.write_bytes(b'pub import std.ascii_digits ( ascii_decimal_suffix )\n')
        self.assertEqual(format_preview.preview(self.source, self.root),
                         b'pub import std.ascii_digits (ascii_decimal_suffix)\n')

    def test_private_scratch_can_use_an_indirect_temp_directory(self):
        scratch = self.root.parent / 'scratch'
        scratch.mkdir()
        alias = self.root.parent / 'tmp'
        alias.symlink_to(scratch, target_is_directory=True)
        with patch.dict(os.environ, TMPDIR=str(alias)):
            result = self.command()
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout, EXPECTED)
        self.assertEqual(self.source.read_bytes(), ORIGINAL)

    def test_invalid_imported_body_blocks_output(self):
        self.sibling.write_text('pub fn pair(a b:word):word => missing\n')
        result = self.command()
        self.assertEqual(result.returncode, 2, result.stderr)
        self.assertEqual(result.stdout, b'')
        self.assertIn(b'missing', result.stderr)

    def test_unchecked_file_and_redirected_import(self):
        unused = self.root / 'unused.vive'
        unused.write_bytes(self.sibling.read_bytes())
        link = self.root / 'alias.vive'
        link.symlink_to(self.source)
        with self.assertRaisesRegex(ValueError, 'direct source'):
            format_preview.preview(link, self.root)
        with self.assertRaisesRegex(ValueError, 'not a checked source'):
            format_preview.preview(unused, self.root)
        self.sibling.unlink()
        self.sibling.symlink_to(unused)
        with self.assertRaisesRegex(ValueError, 'direct files'):
            format_preview.preview(self.source, self.root)

    def test_external_and_absolute_dependencies_emit_nothing(self):
        outside = self.root.parent / 'leaf'
        for location in (str(self.leaf), '../leaf'):
            with self.subTest(location=location):
                if location == '../leaf':
                    self.leaf.rename(outside)
                self.manifest.write_text(MANIFEST.replace('"leaf"', f'"{location}"'))
                result = self.command()
                self.assertEqual(result.returncode, 2, result.stderr)
                self.assertEqual(result.stdout, b'')
                self.assertIn(b'dependenc', result.stderr)
                self.assertEqual(self.source.read_bytes(), ORIGINAL)

    def test_stale_inputs_after_review(self):
        compare = format_preview.compare
        for path in (self.source, self.sibling, self.manifest, self.leaf / 'lib.vive'):
            def concurrent_edit(before, after):
                result = compare(before, after)
                with path.open('ab') as stream:
                    stream.write(b'# concurrent edit\n')
                return result

            with self.subTest(path=path), patch.object(format_preview, 'compare', concurrent_edit):
                with self.assertRaisesRegex(ValueError, 'stale'):
                    format_preview.preview(self.source, self.root)

    def test_reject_checked_changes_even_when_caller_still_typechecks(self):
        # Exercise the real review with valid but non-spacing candidate edits.
        spacing = format_preview.spacing
        for original, replacement in (('pair(x, base)', 'pair(base, x)'), ('compute(', 'renamed(')):
            def changed(source, *, standalone):
                return spacing(source, standalone=standalone).replace(original, replacement)

            with self.subTest(edit=replacement), patch.object(format_preview, 'spacing', changed):
                with self.assertRaisesRegex(ValueError, 'changed checked program') as caught:
                    format_preview.preview(self.source, self.root)
                self.assertIn('compute', str(caught.exception))
                self.assertEqual(self.source.read_bytes(), ORIGINAL)


if __name__ == '__main__':
    unittest.main()
