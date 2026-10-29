"""Do not accept a stale query, missing source refusal, or a wider grant."""
from copy import deepcopy
import json
from pathlib import Path
import unittest

from surface.tests.operations.settlement.nested.source.evidence import validate_edits

ROOT=Path(__file__).resolve().parents[2]


class OperationSourceEditEvidence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.record=json.loads((ROOT/'docs/spec/results/surface-nested-source-edits.json').read_text())

    def test_both_engines_and_actual_repairs(self):
        validate_edits(self.record)

    def test_omitted_or_forged_receipts_fail(self):
        for mutation in ('missing-query','missing-refusal','wrong-location','stale-mask','new-authority','public','native'):
            record=deepcopy(self.record)
            if mutation=='missing-query':record['commands'].pop(0)
            elif mutation=='missing-refusal':record['source_rejections'].pop()
            elif mutation=='wrong-location':record['source_rejections'][0]['diagnostic']['line']=1
            elif mutation in ('stale-mask','new-authority'):
                receipt=next(c for c in record['commands'] if c['label']=='compiled-masks-query')
                interface=json.loads(receipt['stdout'])
                if mutation=='stale-mask':
                    next(p for p in interface['procedures'] if p['name']=='close_ready')['formals'][1]['err']=False
                else:next(n for n in interface['nominals'] if n['name']=='Ready')['constructible']=True
                receipt['stdout']=json.dumps(interface)
            elif mutation=='public':record['public_surface_nesting']=True
            else:record['native_execution']=True
            with self.subTest(mutation=mutation),self.assertRaises((AssertionError,KeyError)):
                validate_edits(record)


if __name__=='__main__':unittest.main()
