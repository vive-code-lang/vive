"""The maintained word-vector library uses existing checked owner bindings."""
import json
from pathlib import Path
import shutil
import tempfile
import unittest

from surface.tests.native import Diagnostic, export, load
from surface.tests.component import test_unchanged_scalar_match as previous

ROOT = Path(__file__).resolve().parents[3]
PACKET = ROOT / 'surface/tests/stdlib/vector'
LIBRARY = ROOT / 'surface/std/vector.vive'


def edited(text, edits):
    for item in edits:
        if text.count(item['old']) != item['count']:
            raise AssertionError('frozen edit occurrence count differs')
        text = text.replace(item['old'], item['new'])
    return text


class StandardVector(unittest.TestCase):
    provider = previous.UnchangedScalarMatch.provider
    core_admits = previous.UnchangedScalarMatch.core_admits

    def test_public_library_and_vendored_bytes_have_exact_contracts(self):
        frozen = (PACKET / 'std/vector.vive').read_text()
        additions = [
            'pub len(view vec:Vector)->Result[Count,Refused] = vector_len[word];\n',
            'pub capacity(view vec:Vector)->Result[Count,Refused] = vector_capacity[word];\n',
            'pub get(view vec:Vector,index:Count)->Result[Value,Empty] = vector_read_word;\n',
            'pub insert(edit vec:Vector,index:Count,item:Value)->Result[Done,Refused] = vector_insert[word];\n',
            'pub remove(edit vec:Vector,index:Count)->Result[Value,Empty] = vector_remove[word];\n',
            'pub swap_remove(edit vec:Vector,index:Count)->Result[Value,Empty] = vector_swap_remove[word];\n',
            '\npub replace(edit vec:Vector,index:Count,item:Value)->Result[Value,Empty] = vector_replace_word;\n',
        ]
        production = LIBRARY.read_text()
        for added in additions:
            self.assertEqual(production.count(added), 1)
            production = production.replace(added, '')
        original, separator, suffix = production.partition('\npub sum Search {')
        self.assertEqual(original, frozen)
        self.assertEqual(separator, '\npub sum Search {')
        self.assertTrue(suffix.startswith(' Found(Count), Missing, ReadRefused }\n'))
        self.assertEqual(suffix.count('pub find('), 1)
        with tempfile.TemporaryDirectory() as temporary:
            provider = self.provider(ROOT / 'core/std/vector_transfer.vive', Path(temporary))
            api = load(LIBRARY, provider).api()
            self.assertEqual(set(api['functions']), {'init', 'push', 'pop', 'release',
                'reserve', 'reserve_exact', 'shrink_to', 'shrink_to_fit', 'split_off', 'append', 'len', 'capacity', 'get', 'find', 'insert', 'remove', 'swap_remove', 'replace', 'contains', 'is_empty'})
            for name in ('Count', 'Value'):
                self.assertEqual(api['domains']['std.vector.' + name], [0, '18446744073709551615'])
            self.assertEqual(api['functions']['append']['access'], {'vec': 'edit', 'donor': 'edit'})
            self.assertEqual(api['functions']['split_off']['result'],
                {'Result': ['std.vector.Vector', 'std.vector.Refused']})
            self.assertEqual(api['functions']['release']['access'], {'vec': 'take'})
            for name in ('len', 'capacity'):
                self.assertEqual(api['functions'][name]['access'], {'vec': 'view'})
                self.assertEqual(api['functions'][name]['result'],
                    {'Result': ['std.vector.Count', 'std.vector.Refused']})
            self.assertEqual(api['functions']['get']['access'], {'vec': 'view'})
            self.assertEqual(api['functions']['get']['result'],
                {'Result': ['std.vector.Value', 'std.vector.Empty']})
            self.assertTrue(api['functions']['append']['surface_only'])

    def test_split_application_emits_admitted_Core_in_both_modes(self):
        with tempfile.TemporaryDirectory() as temporary:
            directory = Path(temporary)
            provider = self.provider(ROOT / 'core/std/vector_transfer.vive', directory)
            checked = load(PACKET / 'application.vive', provider)
            self.assertEqual(checked.api('run')['domains']['vector_split_client.Index'],
                [0, '18446744073709551615'])
            for mode in ('inline', 'shared'):
                core, mapping = export(checked, 'run', calls=mode)
                self.assertTrue(mapping)
                target = directory / (mode + '.vive')
                target.write_text(core)
                self.core_admits(target)

    def test_nominal_private_provider_and_native_entry_boundaries(self):
        fences = json.loads((PACKET / 'FENCES.json').read_text())
        base = (PACKET / 'application.vive').read_text()
        with tempfile.TemporaryDirectory() as temporary:
            directory = Path(temporary)
            shutil.copytree(PACKET / 'std', directory / 'std')
            provider = self.provider(ROOT / 'core/std/vector_transfer.vive', directory)
            for row in fences['refusals']:
                with self.subTest(case=row['id']):
                    path = directory / (row['id'] + '.vive')
                    checked = load(path, provider, source=edited(base, row['control_edits']))
                    if row['id'] == 'native-owner-entry':
                        export(checked, 'run')
                        owner = load(LIBRARY, provider)
                        with self.assertRaises(Diagnostic) as caught:
                            export(owner, 'append')
                    elif row['id'] == 'missing-checked-library':
                        with self.assertRaises(Diagnostic) as caught:
                            load(path, source=base)
                    else:
                        with self.assertRaises(Diagnostic) as caught:
                            load(path, provider, source=edited(base, row['candidate_edits']))
                    self.assertEqual(caught.exception.code, row['expected_code'])


if __name__ == '__main__':
    unittest.main()
