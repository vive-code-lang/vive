"""Reopen the checked bodies of borrowed windows and indexed accesses."""
import json
from pathlib import Path
import subprocess
import tempfile

from check import PACKED, SOURCE, VIVE


def prove(source, name, *additional):
    proof = json.loads(subprocess.check_output([VIVE, 'coverage', source, name]))
    for claim in ('sourceFramed', *additional):
        result = proof['exports'][0]['proofs'][claim]
        assert result['status'] == 'proved', (name, result)


def prove_indices(probe):
    for index in ('next(edit c.at)?', 'sqrt(f32(next(edit c.at)?)).bits'):
        probe.write_text(f"""record Cursor at:word derive copy forget
record Reader rows:slots<cell<word>> cursor:Cursor
fn next(edit n:word) -> i:word
  n += 1
  return 0
pub fn read_one(edit r:Reader) -> value:word
  place c = r.cursor
  return r.rows[c.at][{index}]
""")
        prove(probe, 'read_one')


if __name__ == '__main__':
    prove(PACKED, 'duplicate')
    for name in ('history_read', 'copy_cell', 'field_windows', 'mark_split', 'split_pairs', 'read_pair', 'order_ties'):
        prove(SOURCE, name)
    prove(SOURCE, 'field_choice', 'sourceOwnership')
    prove(SOURCE, 'field_suffix', 'sourceOwnership')
    prove(SOURCE, 'copy_entry', 'renderedObjects')
    for name in ('shift_entries', 'swap_pairs', 'save_history'):
        prove(SOURCE, name, 'selectedLink', 'workerSeparation', 'renderedObjects',
              'dispatchEntry', 'interleaving')
    with tempfile.TemporaryDirectory() as tmp:
        prove_indices(Path(tmp) / 'loans.vive')
