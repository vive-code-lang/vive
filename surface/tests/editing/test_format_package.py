"""Exercise spacing in a checked package with both file and package imports."""
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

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
  base:=inc( x )? # leave (a,b)
  return pair( x ,base )?
'''
EXPECTED = b'''module lib
import "pair.vive" (pair)
import leaf (inc)
pub fn compute(x:word):word
  base := inc(x)? # leave (a,b)
  return pair(x, base)?
'''


class PackagePreview(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name) / 'app'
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

    def test_standard_module_stays_in_the_sdk(self):
        self.manifest.write_text(MANIFEST + 'std = { modules = "ascii_digits" }\n')
        self.source.write_bytes(b'pub import std.ascii_digits ( ascii_decimal_suffix )\n')
        self.assertEqual(format_preview.preview(self.source, self.root),
                         b'pub import std.ascii_digits (ascii_decimal_suffix)\n')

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
                with self.assertRaisesRegex(ValueError, 'changed checked program'):
                    format_preview.preview(self.source, self.root)
                self.assertEqual(self.source.read_bytes(), ORIGINAL)


if __name__ == '__main__':
    unittest.main()
