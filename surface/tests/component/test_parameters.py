"""Typed variant parameters keep tag payloads and private snapshots intact."""
from ctypes import c_uint64 as Word
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from core.tests.integration.scalar_cases import CORE, Probe, check_probes
from surface.tests.fixtures.word_outcomes import check_outcomes
from surface.tests.parameters.holdouts import SOURCE, replay


class OutcomeParameters(unittest.TestCase):
    def test_original_variant_outcomes(self):
        cases = json.loads(SOURCE.with_name('cases.json').read_text())['cases']
        for name in dict.fromkeys(row['entry'] for row in cases):
            with self.subTest(entry=name):
                rows = [row for row in cases if row['entry'] == name]
                width = 1 if name in ('project', 'flip') else 3
                check_outcomes(SOURCE, 'test_' + name, width, rows)

    def test_duplicated_and_mixed_width_actuals(self):
        replay()

    def test_expanding_a_group_and_naming_a_private_result_preserves_the_api(self):
        source = SOURCE.read_text()
        expanded = source.replace('val work final:Outcome', 'val work:Outcome, val final:Outcome')
        expanded = expanded.replace('fn pass(work:Outcome) =>', 'fn pass(work:Outcome):Outcome =>')
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'source.vive'
            apis = []
            for program in (source, expanded):
                path.write_text(program)
                apis.append(json.loads(subprocess.check_output([CORE / '.lake/build/bin/declarations', path])))
            self.assertEqual(apis[0], apis[1])
            self.assertFalse({'join', 'replace', 'pass'} & {p['name'] for p in apis[0]['procedures']})

    def test_a_public_parameter_gives_each_nested_case_its_type(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'nested.vive'
            path.write_text("""import std.result (Result)
pub fn accept(val packet:Result<Result<word,word>,word>):word
  match packet
    Ok(inner) =>
      match inner
        Ok(n) => return n
        Err(e) => return e + 1
    Err(e) => return e + 2
pub fn run(flag:word):word
  if flag == 0
    return accept(Ok(Err(7)))?
  return accept(Err(4))?
""")
            check_probes(path, [Probe('run', [Word], Word, [(0, 8), (1, 6)])])


if __name__ == '__main__':
    unittest.main()
