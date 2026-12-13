"""Grouped byte exports preserve result types and reject stale providers."""
import json
from pathlib import Path
import tempfile
import unittest

from surface.tests.fixtures.providers import BYTE_HERE as HERE
from surface.tests.native import Diagnostic, request
from surface.tools import export_groups as groups

SOURCE = HERE / 'typed.vive'
ENTRIES = ['header', 'via', 'window', 'ignore', 'repeated']


class ByteExportBatch(unittest.TestCase):
    def setUp(self):
        self.base = Path(self.enterContext(tempfile.TemporaryDirectory()))

    def test_grouped_exports_preserve_each_entry_and_result(self):
        for bundle in (False, True):
            dest = self.base / str(bundle)
            plan = groups.prepare(SOURCE, ENTRIES, output_dir=dest, bundle=bundle)
            self.assertFalse(dest.exists())
            groups.publish(plan, dest)
            manifest = json.loads((dest / 'manifest.json').read_text())
            self.assertEqual([item['entry'] for item in manifest['entries']], ENTRIES)
            for item in manifest['entries']:
                entry = item['entry']
                with self.subTest(bundle=bundle, entry=entry):
                    self.assertEqual(item['api'], request('api', path=SOURCE, entry=entry))
                    path = dest / manifest.get('core_module', item['core'])
                    inputs = ['hex:ff0a03ff', 1, 3] if entry == 'window' else ['hex:0a03']
                    result = request('run', path=path, entry=item['core_entry'], inputs=inputs)['observation']
                    payload = [5] if entry == 'ignore' else [5, 3, 1]
                    self.assertEqual(result, dict(status='ok', result=dict(tag='Ok', payload=payload)))

    def test_invalid_final_entry_does_not_publish_earlier_entries(self):
        dest = self.base / 'out'
        for names in ([], ['header', 'header'], ['header', 'helper'], ['header', 'missing'], ['header', '../via']):
            with self.subTest(entries=names), self.assertRaises((groups.ExportGroupError, Diagnostic)):
                groups.prepare(SOURCE, names, output_dir=dest)
            self.assertFalse(dest.exists())

    def test_changed_provider_cannot_publish_a_stale_plan(self):
        provider = self.base / 'reader.vive'
        provider.write_text('pub fn first(input:bytes):word => input[0]\n')
        source = self.base / 'source.vive'
        source.write_text('import "reader.vive" (first)\n'
                          'pub fn head(input:bytes):word => first(input)?\n'
                          'pub fn next(input:bytes):word => first(input[1..])?\n')
        dest = self.base / 'out'
        plan = groups.prepare(source, ['head', 'next'], output_dir=dest)
        provider.write_text('pub fn first(edit input:mutbytes):word => input[0]\n')
        with self.assertRaises(groups.ExportGroupError) as err:
            groups.publish(plan, dest)
        self.assertEqual(err.exception.code, 'S_STALE')
        self.assertFalse(dest.exists())
        with self.assertRaises(Diagnostic):
            groups.prepare(source, ['head', 'next'], output_dir=dest)


if __name__ == '__main__':
    unittest.main()
