"""Copy a word before editing the vector or transferring an index argument."""
import json
from pathlib import Path
import tempfile

from surface.tests.fixtures.core import collection_rows
from surface.tests.fixtures.vector import CLIENT, STDLIB, VectorCases, roles


class VectorIndexedRead(VectorCases):
    def test_word_copy_survives_edits_without_a_live_loan(self):
        self.replay('vector-get', 'get')
        self.assertIsNone(roles()['vector_read_word'][-1]['loanFrom'])
        self.assertEqual(roles()['vector_get'][-1]['loanFrom'], 'vec')
        self.refuses('fn wrong(vec:&buffer<word>) -> item:&word@vec\n  return vector_read_word(vec, 0)?',
                     'expected word, found ref<word>')

    def test_narrowing_a_copied_word_settles_the_owner(self):
        control = json.loads((STDLIB / 'vector-get/GUARD-CONTROL.json').read_text())
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'narrow.vive'
            source = CLIENT.read_text().replace('    current := vec[index]',
                                                '    on fail fail\n    check := Tiny(saved)\n    current := vec[index]')
            path.write_text(source + '\ndomain Tiny = 0\n')
            self.assertEqual(collection_rows(path, [control], entry='get'), [control['reference_expected']])

    def test_wrong_index_modes_and_arity(self):
        for args, reason in (('edit i', "declares 'index:word'"),
                             ('absent: i', "missing required input 'index'"),
                             ('i, &other', 'expects 2 inputs')):
            with self.subTest(args=args):
                self.refuses('fn wrong(edit vec other:buffer<word>, edit i:word):word => '
                             f'vector_read_word(&vec, {args})?', reason)

    def test_transferring_a_copy_preserves_the_callers_index(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'once.vive'
            path.write_text("""import std.vector as v
fn once(vec:&v.Vector<word>, take index:word):word => vec[index]
pub fn run(index:word) -> value after:word
  using vec := v.init<word>(2)?
  v.push(edit vec, 11)?
  v.push(edit vec, 22)?
  saved := index
  on fail return 0, index
  item := once(&vec, move saved)?
  return item, index
""")
            rows = collection_rows(path, [{'inputs': [1]}, {'inputs': [2]}], entry='run')
            self.assertEqual([r['words'] for r in rows], [[22, 1], [0, 2]])
