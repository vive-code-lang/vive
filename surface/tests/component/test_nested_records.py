"""Nested copies preserve earlier field reads through private and imported calls."""
from ctypes import c_bool as Bool, c_uint64 as Word
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from core.tests.integration.scalar_cases import CORE, Probe, check_probes
from surface.tests.fixtures.word_outcomes import check_outcomes

RECORDS = CORE.parent / 'surface/tests/records'
PACKET = RECORDS / 'nested'
SOURCE = RECORDS / 'inference/checked.vive'


class NestedRecords(unittest.TestCase):
    def setUp(self):
        work = tempfile.TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.path = Path(work.name) / 'client.vive'

    def snapshots(self, text, rows, prefix=''):
        self.path.write_text(text + f"""
pub fn observe(n flag:word):word
  return word({prefix}nested({prefix}Wide(n),flag != 0)?)
""")
        cases = []
        for row in rows:
            expected = row['expected']
            words = [] if expected['status'] == 'trap' else [expected['value']]
            cases.append(dict(inputs=row['inputs'], expected=dict(status=expected['status'], words=words)))
        check_outcomes(self.path, 'observe', 1, cases)

    def test_original_bounds_and_snapshots(self):
        data = json.loads((PACKET / 'CASES.json').read_text())
        rows = data['behaviors']
        text = SOURCE.read_text()
        self.snapshots(text, [r for r in rows if r['accepted'] == 'P01-nested-snapshots'])
        pair, bundle = (line for line in text.splitlines() if line.startswith('record '))
        forward = text.replace(pair + '\n' + bundle, bundle + '\n' + pair)
        self.snapshots(forward, [r for r in rows if r['accepted'] == 'P02-acyclic-forward-reference'])
        self.path.with_name('nestedlib.vive').write_text(text)
        imported = [r for r in rows if r['accepted'] == 'P03-public-scalar-module-wrapper']
        self.snapshots('import nestedlib as lib\n', imported, 'lib.')

    def test_field_edits_preserve_a_deeper_copy(self):
        row = json.loads((PACKET / 'informed/CASES.json').read_text())['deeper']
        text = SOURCE.read_text().replace('fn capture<', """record Shell data:Bundle derive copy forget
record Crate shell:Shell derive copy forget
fn keep(value:Crate) => value
fn capture<""")
        text = text.replace('  original = Bundle(leaf,0)', '  original.item.left = leaf.left\n  original.bonus = 0')
        text = text.replace('  returned := snapshot(copied)?',
                            '  crate := keep(Crate(Shell(snapshot(copied)?)))?\n  returned := crate.shell.data')
        self.snapshots(text, [row])

    def test_repeated_nested_layout_keeps_its_leaf(self):
        decls = ['record R0 bit:bool derive copy forget']
        body = ['fn copy(x:R9) => x', 'pub fn run(n:word, flag:bool):word', '  r0 := R0(flag)']
        for i in range(1, 10):
            decls.append(f'record R{i} left right:R{i-1} derive copy forget')
            body.append(f'  r{i} := R{i}(r{i-1},r{i-1})')
        body += ['  copied := copy(r9)?', '  return if copied' + '.left' * 9 + '.bit then n else 0']
        self.path.write_text('\n'.join(decls + body) + '\n')
        check_probes(self.path, [Probe('run', [Word, Bool], Word, [(7, True, 7), (7, False, 0)])])

    def test_cycles_unknown_fields_and_foreign_children_refuse(self):
        text = SOURCE.read_text()
        twin = text.replace('record Bundle', 'record Twin left:Count ready:bool derive copy forget\nrecord Bundle')
        for rejected, reason in (
            ('record A self:A\n' + text, 'cyclic record layout'),
            ('record A b:B\nrecord B a:A\n' + text, 'cyclic record layout'),
            (text.replace('returned.bonus', 'returned.item.missing'), "has no field 'missing'"),
            (text.replace('returned.item.ready', 'returned.item.missing'), "has no field 'missing'"),
            (twin.replace('Bundle(leaf,1)', 'Bundle(Twin(0,true),1)'), 'Twin'),
        ):
            with self.subTest(reason=reason):
                self.path.write_text(rejected)
                result = subprocess.run([CORE / '.lake/build/bin/vive', 'check', self.path],
                                        capture_output=True, text=True)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn(reason, result.stderr)


if __name__ == '__main__':
    unittest.main()
