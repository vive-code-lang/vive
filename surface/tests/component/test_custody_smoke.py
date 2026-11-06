"""Pure controls for the separately frozen current-Core client smoke receiver."""
from copy import deepcopy
from collections import Counter
import importlib.util
import json
from pathlib import Path
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from surface.tests.component.custody_support import ROOT, SOURCE, SourceFixture


def module(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    value = importlib.util.module_from_spec(spec); spec.loader.exec_module(value)
    return value


smoke = module(ROOT/'surface/tests/context/custody/runtime_smoke.py', '_custody_smoke_control')
codec = module(ROOT/smoke.CODEC, '_custody_smoke_literal_control')
CASE = json.loads((ROOT/smoke.CASE).read_text())


class CustodySmoke(SourceFixture):
    def test_exact_full_and_selected_API_literals_match_normal_Source(self):
        checked = self.checked()
        self.assertEqual(checked.api(), smoke.api_literal(False))
        self.assertEqual(checked.api('run'), smoke.api_literal(True))
        self.assertEqual(len(SOURCE.splitlines()), 53)
        self.assertTrue(SOURCE.endswith('\n'))

    def test_frozen_control_merge_and_three_script_environments(self):
        rows = smoke.rows(CASE)
        self.assertEqual(len(rows), 4)
        self.assertEqual(len({codec.canonical(r['provider']) for r in rows}), 3)
        self.assertEqual(rows[2]['provider']['read_code'], 0)
        self.assertEqual(rows[2]['result'], ['Err', 9])
        self.assertEqual(rows[3]['provider']['bytes'], [64])
        self.assertEqual(rows[3]['provider']['close_code'], 64)
        self.assertEqual(rows[3]['result'], ['Trap'])
        changed = deepcopy(CASE); changed['cases'].pop()
        with self.assertRaises(ValueError):
            smoke.rows(changed)

    def test_plan_has_all_eight_reference_and_twenty_four_native_cells(self):
        rows = smoke.rows(CASE); out = self.path.parent
        scripts = {codec.canonical(r['provider']):dict(id='script-'+str(i),path=out/('script-'+str(i)+'.vive'))
                   for i,r in enumerate(rows)}
        # Key deduplication produces three environments; values only name the paths.
        r = SimpleNamespace(out=out, source=out/'source.vive', provider=out/'provider.vive',
            rows=rows, scripts=scripts, transport=out/'result.c', observer=out/'observer.c',
            tools=dict(python='/fake/python',cc='/fake/clang',lake='/fake/lake'),
            units=[dict(id=s,style=s,directory=out/s,core=out/s/'generated.vive') for s in ('inline','shared')])
        latch = SimpleNamespace(REFERENCE='surface/tests/results/Reference.lean',MODES={
            'O0':['-O0'],'O2':['-O2'],'sanitized':['-O1','-fsanitize=address,undefined','-fno-sanitize-recover=all']})
        plan = smoke.plan(r,latch,codec)
        self.assertEqual(len(plan),83)
        self.assertEqual(dict(Counter(p['kind'] for p in plan)),smoke.COUNTS)
        self.assertEqual({(p['unit'],p['case']) for p in plan if p['kind']=='Reference'},
                         {(s,row['id']) for s in ('inline','shared') for row in rows})
        self.assertEqual({(p['unit'],p['mode'],p['case']) for p in plan if p['kind']=='native'},
                         {(s,m,row['id']) for s in ('inline','shared') for m in latch.MODES for row in rows})
        self.assertEqual(sum(p.get('retire',False) for p in plan),6)
        self.assertTrue(all(p['case']==rows[-1]['id'] for p in plan if p.get('retire')))
        r.rows = rows[:-1]
        with self.assertRaises(ValueError):
            smoke.plan(r,latch,codec)

    def test_build_receipt_requires_all_seven_exact_successful_targets(self):
        value = dict(status='built-current-integrated-Core',source_revision=smoke.CORE,
            actual_core_tools_built_from=smoke.CORE,core_tree=smoke.CORE_TREE,targets=smoke.TARGETS,failures=[],
            commands=[dict(target=t,outcome='completed',returncode=0,argv=['lake','build',t]) for t in smoke.TARGETS])
        smoke.build_provenance(value)
        for key in ('core_tree','source_revision','actual_core_tools_built_from'):
            wrong=deepcopy(value);wrong[key]='0'*40
            with self.subTest(key=key),self.assertRaises(ValueError):smoke.build_provenance(wrong)
        for mutate in ('missing','failed','boolean'):
            wrong=deepcopy(value)
            if mutate=='missing':wrong['commands'].pop()
            elif mutate=='failed':wrong['failures']=['partial']
            else:wrong['commands'][0]['returncode']=False
            with self.subTest(mutate=mutate),self.assertRaises(ValueError):smoke.build_provenance(wrong)

    def test_error_zero_and_trap_observer_fields_are_not_synthesized(self):
        rows=smoke.rows(CASE)
        self.assertEqual(codec.reference_literal(rows[2],'result')['words'],[1,9])
        self.assertEqual(codec.reference_literal(rows[3],'result')['ok'],False)
        for row in rows:
            literal=codec.native_literal(row,'result');codec.check_native(literal,row,'result')
            changed=deepcopy(literal);changed['physical']['logical_native_token']=99
            with self.assertRaises(ValueError):codec.check_native(changed,row,'result')
        changed=codec.native_literal(rows[3],'result');changed['outputs_after']=[0,0,0]
        with self.assertRaises(ValueError):codec.check_native(changed,rows[3],'result')


if __name__=='__main__':unittest.main()
