"""Retained receipt corruption must fail independently of Python assertions."""
from copy import deepcopy
import gzip
from importlib import import_module
import json
from pathlib import Path
import subprocess
import sys
import unittest

evidence = import_module('surface.tests.libraries.borrowed-bytes.helpers.evidence')
ROOT = Path(__file__).resolve().parents[3]
RESULTS = ROOT/'docs/research/results/surface-helper-windows'


def receipt(name):
    return json.loads(gzip.decompress((RESULTS/(name+'.json.gz')).read_bytes()))


class HelperWindowEvidence(unittest.TestCase):
    def test_retained_runtime_and_mutations_match_literal_oracles(self):
        self.assertEqual(evidence.validate_runtime(receipt('runtime')),
            dict(source_reference=94, source_native=564, manual_reference=4, manual_native=24, nulls=6))
        self.assertEqual(evidence.validate_mutations(receipt('mutations')),
            dict(core_counterexamples=2, trace_only_source_edits=1))

    def test_wrong_native_value_and_boolean_word_are_rejected(self):
        for value in (99, True):
            data = receipt('runtime')
            selected = next(row for row in data['native'] if row['observed']['words'] == [1,16])
            selected['observed']['words'][0] = value
            with self.subTest(value=value), self.assertRaises(ValueError):
                evidence.validate_runtime(data)

    def test_changed_independent_inputs_and_missing_reference_are_rejected(self):
        for kind in ('input', 'reference'):
            data = receipt('runtime')
            if kind == 'input':
                data['reference'][0]['cases'][0]['bytes'] = [0]
            else:
                data['reference'].pop()
            with self.subTest(kind=kind), self.assertRaises(ValueError):
                evidence.validate_runtime(data)

    def test_missing_guard_placement_and_sanitizer_are_rejected(self):
        for kind in ('observation', 'sanitizer'):
            data = receipt('runtime')
            if kind == 'observation':
                data['native'].pop()
            else:
                row = next(row for row in data['commands'] if row['label'].endswith('-sanitized-build'))
                row['argv'].remove('-fsanitize=address,undefined')
            with self.subTest(kind=kind), self.assertRaises(ValueError):
                evidence.validate_runtime(data)

    def test_failed_duplicate_and_incomplete_receipts_are_rejected(self):
        for kind in ('status', 'exit', 'duplicate'):
            data = receipt('runtime')
            if kind == 'status':
                data['status'] = 'running'
            elif kind == 'exit':
                data['commands'][0]['returncode'] = 1
            else:
                data['commands'].append(deepcopy(data['commands'][0]))
            with self.subTest(kind=kind), self.assertRaises(ValueError):
                evidence.validate_runtime(data)

    def test_trace_only_requires_exact_trace_and_unchanged_values(self):
        for kind in ('value', 'trace'):
            data = receipt('mutations')
            row = data['controls'][-1]
            row['native']['words' if kind == 'value' else 'trace'] = [0]
            with self.subTest(kind=kind), self.assertRaises(ValueError):
                evidence.validate_mutations(data)

    def test_mutation_tool_failures_and_missing_admission_are_rejected(self):
        for kind in ('exit', 'admission'):
            data = receipt('mutations')
            if kind == 'exit':
                data['commands'][0]['returncode'] = 1
            else:
                row = next(row for row in data['commands'] if row['label'] == 'strip-helper-window-admit')
                row['stdout'] = 'not checked'
            with self.subTest(kind=kind), self.assertRaises(ValueError):
                evidence.validate_mutations(data)

    def test_stripped_runtime_admission_build_and_authority_receipts_are_rejected(self):
        for suffix in ('-build', '-check', '-grant', '-emit', '-export'):
            data = receipt('runtime')
            data['commands'] = [row for row in data['commands'] if not row['label'].endswith(suffix)]
            with self.subTest(suffix=suffix), self.assertRaises(ValueError):
                evidence.validate_runtime(data)

    def test_mutation_summary_cannot_replace_execution_receipts(self):
        for kind in ('admission-only', 'wrong-raw-reference', 'wrong-raw-native'):
            data = receipt('mutations')
            if kind == 'admission-only':
                data['commands'] = [row for row in data['commands'] if row['label'].endswith('-admit')]
            else:
                suffix = 'reference' if kind == 'wrong-raw-reference' else 'native'
                row = next(row for row in data['commands'] if row['label'] == 'strip-helper-window-'+suffix)
                answer = json.loads(row['stdout'])
                (answer[0] if suffix == 'reference' else answer)['words'] = [1,32]
                row['stdout'] = json.dumps(answer)
            with self.subTest(kind=kind), self.assertRaises(ValueError):
                evidence.validate_mutations(data)

    def test_optimized_python_cannot_erase_receipt_validation(self):
        code = '''import gzip,json,importlib
from pathlib import Path
m=importlib.import_module('surface.tests.libraries.borrowed-bytes.helpers.evidence')
d=json.loads(gzip.decompress(Path('docs/research/results/surface-helper-windows/runtime.json.gz').read_bytes()))
d['native'].pop()
try: m.validate_runtime(d)
except ValueError: print('rejected')
else: raise RuntimeError('optimized interpreter accepted a corrupt receipt')
'''
        result = subprocess.run([sys.executable, '-O', '-c', code], cwd=ROOT,
                                text=True, capture_output=True, timeout=30)
        self.assertEqual((result.returncode, result.stdout, result.stderr), (0, 'rejected\n', ''))


if __name__ == '__main__':
    unittest.main()
