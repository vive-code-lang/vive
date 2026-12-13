"""Exercise typed collection grants against the independent vector and FIFO histories."""
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from surface.tests.fixtures.core import BIN, collection_rows, provider_interface

ROOT = Path(__file__).resolve().parents[1] / 'collections'
BAG = ROOT / 'typed/bag.vive'
CLIENT = ROOT / 'typed/clients.vive'
HOLDOUTS = json.loads((ROOT / 'direct/holdouts.json').read_text())


class CollectionInstances(unittest.TestCase):
    def test_value_and_allocation_histories(self):
        vector = json.loads((ROOT / 'vector/cases.json').read_text())['cases']
        for path, entry, cases in ((CLIENT, 'vector', vector), (CLIENT, 'fifo', HOLDOUTS['deque']),
                                   (BAG, 'identities', HOLDOUTS['identities'])):
            observed = collection_rows(path, cases, entry=entry)
            for case, row in zip(cases, observed, strict=True):
                with self.subTest(entry=entry, inputs=case['inputs'], denial=case.get('deny_allocation')):
                    expected = case['expected']
                    self.assertEqual(row['status'], 'trap' if expected['status'] == 'trapped' else expected['status'])
                    self.assertEqual(row['words'], expected.get('words', []))
                    self.assertEqual(row['elements_held'], 0)
                    if 'allocation_attempts' in expected:
                        self.assertEqual(row['allocation_attempts'], expected['allocation_attempts'])

    def test_release_is_a_module_call(self):
        api = provider_interface(BAG)
        types = {t['name']: t for t in api['nominals']}
        self.assertNotIn('Left', types)
        self.assertFalse(types['Numbers']['constructible'])
        self.assertEqual(types['Numbers']['fields'], [])
        owner, = next(p['formals'] for p in api['procedures'] if p['name'] == 'release')
        self.assertEqual(owner['ty']['name'], 'Numbers')
        self.assertEqual((owner['entry'], owner['ok'], owner['err']), (True, False, False))
        exposed = subprocess.run([BIN / 'nativeC', 'export', BAG, 'release', 'vive_release'],
                                 capture_output=True, text=True)
        self.assertNotEqual(exposed.returncode, 0)
        self.assertIn("cannot expose 'Numbers'", exposed.stderr)

    def rejected(self, path, reason):
        checked = subprocess.run([BIN / 'vive', 'check', path], capture_output=True, text=True)
        self.assertNotEqual(checked.returncode, 0)
        self.assertIn(reason, checked.stderr)

    def test_module_binds_its_own_owners_and_domains(self):
        probes = (
            ('pub fn cross(take n:bag.Numbers)\n  other.release(move n)', 'expected other.Numbers, found bag.Numbers'),
            ('pub fn expose(take n:bag.Numbers)\n  let data:buffer<word>\n  unpack n data\n  drop data',
             "record 'bag.Numbers' is private"),
            ('pub fn forge(take data:buffer<word>) -> n:bag.Numbers\n  return bag.Numbers(move data)', 'bag.Numbers'),
            ('pub fn reveal(take n:bag.Left)\n  drop n', 'bag.Left'),
            ('pub fn scalar(x:bag.Item):other.Item => x', 'expects other.Item'),
        )
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            source = BAG.read_text()
            (root / 'bag.vive').write_text(source)
            (root / 'other.vive').write_text(source.replace('module bag', 'module other'))
            caller = root / 'caller.vive'
            for body, reason in probes:
                with self.subTest(reason=reason):
                    caller.write_text('import bag\nimport other\n' + body + '\n')
                    self.rejected(caller, reason)

    def test_instance_and_terminal_must_match_the_owner(self):
        close = 'invoke finish_right right either'
        probes = (
            (close, 'invoke finish_left right either', 'expected Left, found Right'),
            ('finish_right(take item:Right)', 'finish_right(take item:Left)', 'expected Left, found Right'),
            (close, close + '\n  ' + close, 'not definitely live'),
            ('drop values', 'invoke v.release_empty values either', 'must be vacant'),
            ('v.init<word>', 'v.init', 'cannot infer'),
            ('v.init<word>', 'v.init<word,word>', 'expects 1 type argument'),
            ('v.init<word>', 'v.init<u8>', 'expected buffer<word>, found buffer<u8>'),
            ('v.init<word>', 'init<word>', "unknown procedure 'init'"),
        )
        source = BAG.read_text()
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'bag.vive'
            for old, new, reason in probes:
                with self.subTest(operation=new):
                    path.write_text(source.replace(old, new))
                    self.rejected(path, reason)
