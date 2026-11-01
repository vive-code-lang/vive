"""C81 retains prior resource evidence and separately replays normal bundles."""
from copy import deepcopy
import importlib
import json
from pathlib import Path
import unittest

ROOT=Path(__file__).resolve().parents[3]/'docs/research/results'
terminal=importlib.import_module('surface.tests.resources.failure-scope.loops.terminal-sharing.reconciliation_evidence')
bundle=importlib.import_module('surface.tests.export-groups.bundle_evidence')
exports=importlib.import_module('surface.tests.export-groups.evidence')
byte=importlib.import_module('surface.tests.libraries.borrowed-bytes.av1.source_evidence')


class Core81Reconciliation(unittest.TestCase):
    def test_actual_normal_replay_and_exact_retained_resource_products_qualify(self):
        terminal.validate(json.loads((ROOT/'module-failure-loops/terminal-sharing/c81-reconciliation.json').read_text()))
        bundle.validate_flow(json.loads((ROOT/'export-groups/bundle-c81.json').read_text()))
        exports.validate_refusals(json.loads((ROOT/'export-groups/bundle-c81-refusals.json').read_text()),bundle=True)
        byte.validate_reconciliation(json.loads((ROOT/'borrowed-byte-calls/c81-reconciliation.json').read_text()))
        terminal.validate(json.loads((ROOT/'module-failure-loops/terminal-sharing/call-hint-reconciliation.json').read_text()))
        bundle.validate_flow(json.loads((ROOT/'export-groups/bundle-call-hint.json').read_text()))
        byte.validate_reconciliation(json.loads((ROOT/'borrowed-byte-calls/call-hint-reconciliation.json').read_text()))

    def test_missing_old_programs_queries_and_false_runtime_replay_claims_refuse(self):
        raw=json.loads((ROOT/'module-failure-loops/terminal-sharing/c81-reconciliation.json').read_text())
        for defect in ('command','query','count','runtime'):
            data=deepcopy(raw)
            if defect=='command':data['commands'].pop()
            elif defect=='query':data['stdout_pool'][0]='{}'
            elif defect=='count':data['admissions']=355
            else:data['runtime_reexecuted']=True
            with self.subTest(defect=defect),self.assertRaises((AssertionError,KeyError)):
                terminal.validate(data)


if __name__=='__main__':unittest.main()
