"""Private result inference retains the lexical contracts of nested record values."""
from ctypes import c_bool as Bool, c_uint64 as Word
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from core.tests.integration.scalar_cases import CORE, Probe, check_probes

HERE = CORE.parent / 'surface/tests/records/inference'
BIN = CORE / '.lake/build/bin'


def explicit_results(source):
    for signature, result in (('echo(value:Pair)', 'Pair'), ('snapshot(value:Bundle)', 'Bundle'),
                              ('extract(value:Bundle)', 'Pair')):
        source = source.replace(signature + ' =>', signature + ':' + result + ' =>')
    return source


class RecordInputs(unittest.TestCase):
    def setUp(self):
        workspace = tempfile.TemporaryDirectory()
        self.addCleanup(workspace.cleanup)
        self.path = Path(workspace.name) / 'client.vive'

    def refuses(self, text, reason):
        self.path.write_text(text)
        result = subprocess.run([BIN / 'vive', 'check', self.path], capture_output=True, text=True)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn(reason, result.stderr)

    def test_snapshots_and_projections_keep_the_original_payloads(self):
        original = (HERE / 'checked.vive').read_text()
        rows = json.loads((HERE / 'CASES.json').read_text())['behaviors']
        for row in rows:
            with self.subTest(case=row['id']):
                text = explicit_results(original) if row['id'].endswith('explicit') else original
                if '-module-' in row['id']:
                    self.path.with_name('alpha.vive').write_text(text)
                    text = 'import alpha as a\npub fn run(n:a.Wide, flag:bool):a.Wide => a.scalar(n,flag)?\n'
                    name = 'run'
                elif '-nested-' in row['id']:
                    name = 'nested'
                elif row['id'].endswith('anchors'):
                    name = 'anchors'
                else:
                    name = 'scalar'
                self.path.write_text(text)
                n, flag = row['inputs']
                check_probes(self.path, [Probe(name, [Word, Bool], Word, [
                    (n, bool(flag), row['expected']['value'])])])

    def test_private_result_types_stay_in_the_producer(self):
        self.path.with_name('alpha.vive').write_bytes((HERE / 'checked.vive').read_bytes())
        self.refuses('import alpha (Pair)\npub fn run():word => 1\n', "does not export 'Pair'")

    def test_identical_fields_do_not_supply_a_lexical_input_type(self):
        types = 'record A n:word derive copy forget\nrecord B n:word derive copy forget\n'
        for header in ('fn field(x) => x.n', 'pub fn field(x):word => x.n', 'fn field(x):word',
                       'fn field(edit x):word => x.n'):
            self.refuses(types + header + '\n', "missing type for 'x'")
        helper = 'fn field(x:A) => x.n\n'
        caller = 'pub fn run():word => field(A(1))? + field(B(2))?\n'
        for body in (helper + caller, caller + helper):
            self.refuses(types + body, 'expected A, found B')


if __name__ == '__main__':
    unittest.main()
