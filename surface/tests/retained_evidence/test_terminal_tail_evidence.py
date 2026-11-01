"""Shared-terminal evidence retains complete literal histories and origin maps."""
import importlib
import json
from pathlib import Path
import unittest

evidence=importlib.import_module('surface.tests.resources.failure-scope.loops.evidence')
ROOT=Path(__file__).resolve().parents[3]/'docs/research/results/module-failure-loops/terminal-sharing'
NAMES=['explicit','original','original-narrow','original-shadow','original-nested',
    'shared','malformed','wrong-break','shared-narrow','shared-shadow','shared-nested']


class TerminalTailEvidence(unittest.TestCase):
    def test_all_fresh_controls_and_shared_histories_match_frozen_literals(self):
        records={n:evidence.expand(json.loads((ROOT/(n+'.json')).read_text())) for n in NAMES}
        for report in records.values():evidence.validate(report)
        self.assertEqual(sum(r['reference_observations'] for r in records.values()),300)
        self.assertEqual(sum(r['native_observations'] for r in records.values()),900)
        self.assertEqual(len({r['source_revision'] for r in records.values()}),1)
        self.assertEqual(len({r['core_tools_built_from'] for r in records.values()}),1)
        self.assertEqual(records['explicit']['runs'],records['original']['runs'])
        self.assertEqual(records['original']['runs'],records['shared']['runs'])
        for form in ('narrow','shadow','nested'):
            self.assertEqual(records['original-'+form]['runs'],records['shared-'+form]['runs'])

    def test_missing_cases_flags_origins_and_wrong_nested_rewrites_refuse(self):
        for defect in ('case','flag','origin','nested'):
            name='shared-nested' if defect=='nested' else 'shared'
            data=evidence.expand(json.loads((ROOT/(name+'.json')).read_text()))
            commands={c['label']:c for c in data['commands']}
            if defect=='case':data['runs'].pop()
            elif defect=='flag':commands[data['surface'][0]['label']+'-emit']['argv'].remove('--share-terminals')
            else:
                row=data['surface'][0];report=row['report']['terminal_sharing']
                if defect=='origin':report['origins'][0]['shared_tail'].pop()
                else:report['rewrites']=1
                command=commands[row['label']+'-emit'];reply=json.loads(command['stdout']);reply['report']=row['report']
                command['stdout']=json.dumps(reply)
            with self.subTest(defect=defect),self.assertRaises((AssertionError,KeyError)):
                evidence.validate(data)


if __name__=='__main__':unittest.main()
