"""Core-only receipt corruption cannot become a Surface/native claim."""
import gzip
from importlib import import_module
import json
from pathlib import Path
import subprocess
import sys
import unittest

evidence = import_module('surface.tests.libraries.word-spans.evidence')
ROOT = Path(__file__).resolve().parents[3]
RECEIPT = ROOT/'docs/research/results/readonly-word-spans/core.json.gz'


def receipt():
    return json.loads(gzip.decompress(RECEIPT.read_bytes()))


class WordSpanEvidence(unittest.TestCase):
    def test_actual_core_receipt_and_projection(self):
        self.assertEqual(evidence.validate(receipt()),
                         dict(core=43, adapter=5, byte_binding_refusals=3, source=False, native=False))

    def test_missing_commands_and_false_admission_are_rejected(self):
        for kind in ('missing', 'admission', 'failed'):
            data = receipt()
            if kind == 'missing':
                data['commands'].pop()
            elif kind == 'admission':
                data['commands'][0]['stdout'] = 'not admitted'
            else:
                data['commands'][0]['returncode'] = 1
            with self.subTest(kind=kind), self.assertRaises(ValueError):
                evidence.validate(data)

    def test_core_counts_cannot_claim_source_or_native_execution(self):
        for field in ('source_execution', 'native_execution'):
            data = receipt(); data[field] = True
            with self.subTest(field=field), self.assertRaises(ValueError):
                evidence.validate(data)

    def test_changed_observations_and_raw_receipts_are_rejected(self):
        for kind in ('actual', 'raw', 'missing'):
            data = receipt()
            if kind == 'actual':
                data['observations'][0]['actual'][1]['words'] = [True]
            elif kind == 'missing':
                data['observations'][0]['actual'].pop()
            else:
                row = next(r for r in data['commands'] if r['label'] == 'core-reference')
                answer = json.loads(row['stdout']); answer[0]['ok'] = True; row['stdout'] = json.dumps(answer)
            with self.subTest(kind=kind), self.assertRaises(ValueError):
                evidence.validate(data)

    def test_projection_and_span_kind_cannot_be_erased(self):
        for kind in ('projection', 'span'):
            data = receipt()
            if kind == 'projection':
                data['observations'][1]['actual'][0]['words'] = []
            else:
                proc = next(p for p in data['declarations']['procedures'] if p['name'] == 'read_at')
                proc['formals'][0]['ty'] = {'kind':'bytes'}
            with self.subTest(kind=kind), self.assertRaises(ValueError):
                evidence.validate(data)

    def test_optimized_python_keeps_scope_and_observations_checked(self):
        code = '''import gzip,json,importlib
from pathlib import Path
m=importlib.import_module('surface.tests.libraries.word-spans.evidence')
d=json.loads(gzip.decompress(Path('docs/research/results/readonly-word-spans/core.json.gz').read_bytes()))
d['source_execution']=True
try: m.validate(d)
except ValueError: print('rejected')
else: raise RuntimeError('Core-only evidence promoted to Source under optimized Python')
'''
        result = subprocess.run([sys.executable, '-O', '-c', code], cwd=ROOT,
                                text=True, capture_output=True, timeout=30)
        self.assertEqual((result.returncode, result.stdout, result.stderr), (0,'rejected\n',''))


if __name__ == '__main__':
    unittest.main()
