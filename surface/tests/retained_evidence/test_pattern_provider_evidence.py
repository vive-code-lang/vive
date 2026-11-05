"""Check the focused provider follow-up independently of its original scalar run."""
from copy import deepcopy
import gzip
import json
from pathlib import Path
import subprocess
import unittest

from surface.tests.cross_layer import pattern_providers as r

ROOT = Path(__file__).resolve().parents[3]


class PatternProviderEvidence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        data = json.loads(gzip.decompress((ROOT/'docs/research/results/surface-pattern-bindings/providers.json.gz').read_bytes()))
        cls.data = json.loads(json.dumps(data).replace('$RUN_ROOT',str(ROOT/'.local/retained-pattern-provider-run'))
                              .replace('$VIVE_ROOT',str(ROOT)))
        def blob(pin,path):
            return subprocess.check_output(['git','show',pin+':'+path],cwd=ROOT,text=True)
        cls.items = r.contracts(blob)
        cls.closures = {item['id']:r.closure(item['provider'],
            lambda path:blob(cls.data['source_revision'],path)) for item in cls.items}

    def test_real_focused_receipt_matches_immutable_git_closures_and_locations(self):
        r.validate_report(self.data,self.items,self.closures)
        self.assertEqual(self.data['coverage']['Reference'],0)
        self.assertEqual(self.data['coverage']['native'],0)

    def test_edited_fixture_or_missing_snapshot_cannot_requalify_original_gap(self):
        for edit in ('fixture','snapshot','location'):
            data = deepcopy(self.data)
            if edit == 'fixture':
                data['guards'][1]['providers'][r.PROVIDERS[0]]['hex'] = '00'
            elif edit == 'snapshot': data['commands'].pop()
            else:
                row = next(c for c in data['commands'] if c['label'] == 'using-in-unrelated-function-source')
                answer = json.loads(row['stderr']);answer['diagnostic']['column'] = 1
                row['stderr'] = json.dumps(answer)
            with self.subTest(edit=edit), self.assertRaises(ValueError):
                r.validate_report(data,self.items,self.closures)


if __name__ == '__main__': unittest.main()
