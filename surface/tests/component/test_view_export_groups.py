"""Frozen readonly group contracts and unchanged standalone/publication behavior."""
import json
from pathlib import Path
import tempfile
import unittest

from surface.compiler.frontend import Diagnostic, Emitter
from surface.compiler.modules import load
from surface.compiler.shared import emit_shared
from surface.tools import export_groups as groups

ROOT = Path(__file__).resolve().parents[3]
HERE = ROOT / 'surface/tests/export-groups/views'
ENTRIES = ['read', 'length', 'flip']


class ViewExportGroups(unittest.TestCase):
    def test_manual_APIs_and_all_products_equal_ordinary_entry_emission(self):
        apis = json.loads((HERE / 'APIS.json').read_text())['entries']
        for kind, filename in [('bytes', 'bytes.vive'), ('span', 'words.vive')]:
            source = HERE / filename
            checked = load(source)
            for calls in ('inline', 'shared'):
                for bundle in (False, True):
                    plan = groups.prepare(source, ENTRIES, calls=calls, bundle=bundle)
                    self.assertEqual(plan['manifest']['core_admission'], 'not-run')
                    for item in plan['manifest']['entries']:
                        name = item['core_entry'] if bundle else None
                        text, mapping = (Emitter(checked).program_export(item['entry'], export_name=name)
                            if calls == 'inline' else emit_shared(checked, item['entry'], export_name=name))
                        self.assertEqual(item['api'], apis[kind + '/' + item['entry']])
                        self.assertEqual(plan['files'][item['core']], text)
                        self.assertEqual(json.loads(plan['files'][item['source_map']]),
                                         dict(source=filename, mappings=mapping))

    def test_unused_mutable_root_still_refuses_the_whole_graph(self):
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / 'source.vive'
            source.write_text((HERE / 'bytes.vive').read_text() +
                '\nunused(edit input:Bytes)->Byte {return Byte(input[0]);}\n')
            with self.assertRaises(groups.ExportGroupError) as error:
                groups.prepare(source, ['read'])
            self.assertEqual(error.exception.code, 'S_EXPORT_GROUP')

    def test_nominal_Bytes_and_Words_remain_scalar_domains(self):
        for name in ('Bytes', 'Words'):
            with self.subTest(name=name), tempfile.TemporaryDirectory() as directory:
                source = Path(directory) / 'source.vive'
                source.write_text(f'module nominal; pub domain {name}=0..7; '
                                  f'pub same(value:{name})->{name} {{return value;}}')
                plan = groups.prepare(source, ['same'], bundle=True)
                self.assertEqual(plan['manifest']['entries'][0]['api']['profile'], 'scalar-0')

    def test_private_final_selection_cannot_publish_a_valid_view_prefix(self):
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / 'source.vive'
            source.write_text((HERE / 'bytes.vive').read_text() +
                '\nhidden(view input:Bytes)->Byte {return Byte(input[0]);}\n')
            destination = Path(directory) / 'products'
            with self.assertRaises(Diagnostic) as error:
                groups.publish(groups.prepare(source, ['read', 'hidden']), destination)
            self.assertEqual(error.exception.code, 'S_ENTRY')
            self.assertFalse(destination.exists())

    def test_view_to_edit_source_change_invalidates_the_plan_before_publication(self):
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / 'source.vive'
            source.write_text((HERE / 'bytes.vive').read_text())
            plan = groups.prepare(source, ['read'], bundle=True)
            source.write_text(source.read_text().replace('view input', 'edit input'))
            destination = Path(directory) / 'products'
            with self.assertRaises(groups.ExportGroupError) as error:
                groups.publish(plan, destination)
            self.assertEqual(error.exception.code, 'S_STALE')
            self.assertFalse(destination.exists())

    def test_real_provider_free_CRC_group_retains_original_public_APIs(self):
        source = ROOT / 'surface/tests/algorithms/crc32/direct/candidate.vive'
        apis = json.loads((source.parent / 'APIS.json').read_text())['entries']
        for calls in ('inline', 'shared'):
            plan = groups.prepare(source, ['whole', 'window'], calls=calls, bundle=True)
            self.assertEqual(plan['manifest']['core_module'], 'exports.vive')
            self.assertEqual([item['api'] for item in plan['manifest']['entries']],
                             [apis['whole'], apis['window']])


if __name__ == '__main__':
    unittest.main()
