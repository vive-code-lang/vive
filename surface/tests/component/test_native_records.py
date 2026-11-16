"""Record boundary metadata checked against independently authored layouts."""
import json
from pathlib import Path
import shutil
import tempfile
import unittest

from surface.tests.native import Diagnostic, bind_inputs, export, load

HERE = Path(__file__).parents[1] / 'records/native'
ROOT = HERE.parents[3]


def leaves(api, kind, path=(), start=0):
    if kind not in api.get('records', {}):
        return [(list(path), kind, start)]
    fields = api['records'][kind]
    offsets = api['record_words'][kind]
    result = []
    for (name, child), (mapped, offset, width) in zip(fields, offsets):
        if name != mapped:
            raise ValueError('logical/physical field names disagree')
        part = leaves(api, child, (*path, name), start + offset)
        if len(part) != width:
            raise ValueError('field interval does not match logical leaves')
        result.extend(part)
    return result


class NativeRecords(unittest.TestCase):
    def test_every_boundary_matches_independent_logical_leaf_paths(self):
        checked = load(HERE / 'source.vive')
        expected = json.loads((HERE / 'LAYOUT.json').read_text())['entries']
        for name, row in expected.items():
            with self.subTest(entry=name):
                api = checked.api(name); fn = api['functions'][name]
                actual = []
                for (param, kind), (mapped, start, width) in zip(fn['parameters'], fn['native_words']['parameters']):
                    self.assertEqual(param, mapped)
                    part = leaves(api, kind, (param,), start)
                    self.assertEqual(len(part), width)
                    actual.extend(part)
                result = leaves(api, fn['result'])
                self.assertEqual([p for p, _, _ in actual], row['input_paths'])
                self.assertEqual([t for _, t, _ in actual], row['input_types'])
                self.assertEqual([p for p, _, _ in result], row['result_paths'])
                self.assertEqual([t for _, t, _ in result], row['result_types'])
                self.assertEqual([i for _, _, i in actual], list(range(len(actual))))
                self.assertEqual([i for _, _, i in result], list(range(len(result))))
                export(checked, name)
                export(checked, name, calls='shared')

    def test_non_alphabetic_fields_and_nonzero_domains_keep_their_order(self):
        checked = load(HERE / 'informed/order.vive')
        api = checked.api('project')
        self.assertEqual(api['record_words']['field_order.Odd'], [['z', 0, 1], ['a', 1, 1]])
        self.assertEqual(api['domains']['field_order.N'], [2, 17])
        export(checked, 'project')
        export(checked, 'project', calls='shared')

    def test_scalar_selected_api_bytes_and_fingerprint_are_unchanged(self):
        row = json.loads((HERE / 'REUSED-CONTROLS.json').read_text())['scalar_api_control']
        actual = load(ROOT / row['source']).api(row['entry'])
        self.assertEqual(json.dumps(actual, sort_keys=True), json.dumps(row['expected_api'], sort_keys=True))
        self.assertNotIn('record_words', actual)

    def test_standalone_does_not_acquire_a_record_json_protocol(self):
        checked = load(HERE / 'source.vive')
        with self.assertRaises(Diagnostic) as caught:
            bind_inputs(checked, 'flip', [{'left': 3, 'ready': True}])
        self.assertEqual(caught.exception.code, 'S_UNSUPPORTED')

    def test_visibility_and_nominal_refusals_remain_source_errors(self):
        for row in json.loads((HERE / 'MISUSE.json').read_text())['sources']:
            if row['id'] == 'standalone-record-json':
                continue
            files = row.get('package', {'source.vive': row['source']})
            with self.subTest(case=row['id']), tempfile.TemporaryDirectory() as directory:
                root = Path(directory)
                for target, source in files.items():
                    shutil.copy2(HERE / source, root / target)
                with self.assertRaises(Diagnostic) as caught:
                    checked = load(root / 'source.vive')
                    export(checked, row['entry'])
                self.assertEqual(caught.exception.code, row['expected'])

    def test_dependency_field_order_changes_layout_and_fingerprint(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            client = root / 'source.vive'
            client.write_text('module client; import shapes as sh; pub identity(value:sh.Pair)->sh.Pair { return value; }')
            dep = root / 'shapes.vive'
            original = (HERE / dep.name).read_text()
            results = []
            for fields in ('left:Count; ready:Bool;', 'ready:Bool; left:Count;'):
                dep.write_text(original.replace('left:Count; ready:Bool;', fields))
                results.append(load(client).api('identity'))
            before, after = results
            self.assertEqual(before['record_words']['shapes.Pair'], [['left', 0, 1], ['ready', 1, 1]])
            self.assertEqual(after['record_words']['shapes.Pair'], [['ready', 0, 1], ['left', 1, 1]])
            self.assertNotEqual(before['fingerprint'], after['fingerprint'])


if __name__ == '__main__':
    unittest.main()
