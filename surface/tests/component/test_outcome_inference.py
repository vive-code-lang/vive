"""Private output inference uses the helper's declared variant inputs."""
import json
from pathlib import Path
import re
import subprocess
import tempfile
import unittest

from core.tests.integration.scalar_cases import CORE
from surface.tests.fixtures.word_outcomes import check_outcomes
from surface.tests.parameters.holdouts import SOURCE

CASES = SOURCE.parents[1] / 'inference/outcomes/cases.json'


class PrivateOutcomeInference(unittest.TestCase):
    def setUp(self):
        work = tempfile.TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.path = Path(work.name) / 'input.vive'

    def refuses(self, source, reason):
        self.path.write_text(source)
        result = subprocess.run([CORE / '.lake/build/bin/vive', 'check', self.path], capture_output=True, text=True)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn(reason, result.stderr)

    def test_original_tag_and_payload_cases_in_both_declaration_orders(self):
        rows = json.loads(CASES.read_text())['accepted']
        header, *functions = re.split(r'(?m)^(?=(?:pub )?fn )', SOURCE.read_text())
        for order in (functions, functions[::-1]):
            self.path.write_text(header + '\n'.join(order))
            for row in rows:
                with self.subTest(case=row['id']):
                    entry = row['id'].replace('-', '_')
                    check_outcomes(self.path, entry, len(row['expected']['words']), [row])

    def test_tag_collisions_never_supply_missing_inputs(self):
        for decl in ('fn ignore(x):N => 0', 'pub fn ignore(x):N => 0', 'fn bound(x):Outcome',
                     'fn ignore(edit x):N => 0'):
            self.refuses(SOURCE.read_text() + decl + '\n', "missing type for 'x'")
        self.refuses(SOURCE.read_text().replace('val work:Outcome):Outcome', 'work:Outcome):Outcome'),
                     "'work' is read-only")

    def test_a_caller_cannot_change_the_payload_domain_or_variant(self):
        for expression, reason in (
            ('Result.Err<Mode,N>(0)', 'found Result<Mode,N>'),
            ('Event.Good(3)', 'found Event'),
            ('N(3)', 'found N'),
            ('Err(3)', "unknown procedure 'Err'"),
            ('Result.Err<N,N>(2,3)', 'expects 1 field'),
            ('pass()', 'pass expects 1'),
        ):
            with self.subTest(expression=expression):
                self.refuses(SOURCE.read_text() + f"""pub fn invalid():word
  x := {expression}
  y := pass(x)?
  return 0
""", reason)


if __name__ == '__main__':
    unittest.main()
