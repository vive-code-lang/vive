"""Selected view contracts and independent results through real grouped exports."""
import json
from pathlib import Path
import tempfile
import unittest

from surface.tools import export_groups as groups
from surface.tools.json_wire import encode
from surface.tools.native_frontend import Diagnostic, request

HERE = Path(__file__).resolve().parents[1] / 'export-groups/views'


class ViewExportGroups(unittest.TestCase):
    def replay(self, source, names, cases, contracts):
        for bundle in (False, True):
            with tempfile.TemporaryDirectory() as temp:
                out = Path(temp) / 'group'
                plan = groups.prepare(source, names, bundle=bundle, output_dir=out)
                groups.publish(plan, out)
                manifest = json.loads((out / 'manifest.json').read_text())
                entries = {e['entry']: e for e in manifest['entries']}
                self.assertEqual(list(entries), names)
                for name, entry in entries.items():
                    self.assertEqual(entry['api'], request('api', path=source, entry=name))
                    domains = entry['api'].get('domains', {})
                    self.assertEqual({k: d['bounds'] for k, d in domains.items()},
                                     contracts[name].get('domains', {}))
                    if not bundle:
                        emitted = request('emit-core-export', path=source, entry=name, outputDir=str(out))
                        self.assertEqual((out / entry['core']).read_text(), emitted['core'])
                        mapping = json.loads((out / entry['source_map']).read_text())
                        self.assertEqual(mapping, dict(source=source.name, mappings=emitted['mappings']))
                for case, name, inputs, expected in cases:
                    with self.subTest(bundle=bundle, case=case, entry=name):
                        entry = entries[name]
                        path = out / manifest.get('core_module', entry['core'])
                        actual = request('run', path=path, entry=entry['core_entry'], inputs=encode(inputs))
                        self.assertEqual(actual['observation'], encode(expected))

    def test_readers_keep_their_domains_and_original_results(self):
        answers = json.loads((HERE / 'CASES.json').read_text())
        apis = json.loads((HERE / 'APIS.json').read_text())['entries']
        for kind, filename in [('bytes', 'byte_reader.vive'), ('span', 'word_reader.vive')]:
            cases = []
            for row in answers['normal']:
                if row['kind'] not in (kind, 'none'):
                    continue
                value = row['words'][0] if row['ok'] else None
                if row['entry'] == 'flip':
                    inputs = [bool(row['inputs'][0])]
                    value = bool(value)
                else:
                    data = 'hex:' + bytes(row['data']).hex() if kind == 'bytes' else row['data']
                    inputs = [data, *row['inputs']]
                cases.append((row['id'], row['entry'], inputs,
                              dict(status='ok' if row['ok'] else 'err', result=value)))
            names = answers['entries']
            self.replay(HERE / filename, names, cases, {n: apis[f'{kind}/{n}'] for n in names})

    def test_nominal_Bytes_and_Words_remain_scalar_domains(self):
        for name in ('Bytes', 'Words'):
            with self.subTest(name=name), tempfile.TemporaryDirectory() as temp:
                source = Path(temp) / 'source.vive'
                source.write_text(f'pub domain {name} = 0..=7\npub fn same(value:{name}):{name} => value\n')
                self.replay(source, ['same'], [(name, 'same', [7], dict(status='ok', result=7))],
                       {'same': {'domains': {name: [0, 7]}}})

    def test_hidden_entry_and_late_edit_prevent_publication(self):
        with tempfile.TemporaryDirectory() as temp:
            source, out = Path(temp) / 'source.vive', Path(temp) / 'group'
            source.write_text('pub fn size(input:bytes):word => input.len\nfn hidden():word => 3\n')
            with self.assertRaisesRegex(Diagnostic, 'S_VISIBILITY'):
                groups.publish(groups.prepare(source, ['size', 'hidden'], output_dir=out), out)
            self.assertFalse(out.exists())
            plan = groups.prepare(source, ['size'], bundle=True, output_dir=out)
            source.write_text(source.read_text().replace('input:bytes', 'edit input:mutbytes'))
            with self.assertRaises(groups.ExportGroupError) as error:
                groups.publish(plan, out)
            self.assertEqual(error.exception.code, 'S_STALE')
            self.assertFalse(out.exists())

    def test_crc_group_replays_whole_inputs_and_half_open_windows(self):
        crc = HERE.parents[1] / 'algorithms/crc32'
        apis = json.loads((crc / 'direct/APIS.json').read_text())['entries']
        cases = []
        for row in json.loads((crc / 'CASES.json').read_text())['lawful_window_cases']:
            answer = row['expected']
            expected = dict(status='err', result=None)
            if answer['status'] == 'ok':
                expected = dict(status='ok', result=dict(tag=answer['reply'], payload=[answer['value']]))
            cases.append((row['id'], row['entry'], ['hex:' + row['hex'], *row['inputs']], expected))
        source = HERE.parents[1] / 'libraries/borrowed-bytes/modules/checksum.vive'
        self.replay(source, ['whole', 'window'], cases, apis)


if __name__ == '__main__':
    unittest.main()
