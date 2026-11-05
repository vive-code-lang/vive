"""Preserve development preflight scope without treating it as runtime evidence."""
from copy import deepcopy
import gzip
from importlib import import_module
import json
from pathlib import Path
import unittest

ROOT = Path(__file__).resolve().parents[3]
e = import_module('surface.tests.host-ordering.algorithm.evidence')


def read(name):
    return json.loads(gzip.decompress((ROOT/'docs/research/results/host-ordering-ablation'/name).read_bytes()))


def validate_core(data):
    if data['status'] != 'passed-twelve-Core-units-preflight-only':
        raise ValueError('incomplete preflight')
    wanted = {(arm,style) for arm in ('A0','A1','A0M','A1M','A2','A3') for style in ('inline','shared')}
    if len(data['units']) != 12 or {(u['arm'],u['style']) for u in data['units']} != wanted:
        raise ValueError('missing or duplicate treatment')
    if len(data['commands']) != 36 or len(data['guards']) != 72:
        raise ValueError('incomplete actor/guard scope')
    if any(g['head'] != data['source_revision'] or g['dirty'] for g in data['guards']):
        raise ValueError('dirty source boundary')
    plan, old, behavior = e.contracts()
    unit = e.units(plan,behavior)[0]
    provider = e.frozen(e.PROVIDER)
    source = e.frozen(e.SOURCE)
    for item in data['units']:
        e.rt.check_declaration(item['snapshot']['interface'],unit,old)
        e.audit_bodies(source,provider,item['core'])


class AblationPreflight(unittest.TestCase):
    def test_actual_twelve_core_units_retain_abi_and_call_boundaries(self):
        validate_core(read('core-preflight.json.gz'))

    def test_wrong_abi_or_forbidden_policy_call_cannot_pass(self):
        for kind in ('ABI','delegation','guard'):
            data = deepcopy(read('core-preflight.json.gz'))
            if kind == 'ABI':
                proc = next(p for p in data['units'][0]['snapshot']['interface']['procedures'] if p['name']=='surface_export')
                proc['formals'][-1]['err'] = True
            elif kind == 'delegation': data['units'][0]['core'] += '\n  call ordering_host x y\n'
            else: data['guards'][0]['dirty'] = ' M surface/compiler/checking.py'
            with self.subTest(kind=kind), self.assertRaises(ValueError): validate_core(data)

    def test_documented_migration_failure_is_not_reclassified(self):
        old = read('first-legacy-api-pilot.json.gz')
        self.assertEqual(old['status'],'failed')
        self.assertIn('A2-api',old['error'])
        observed = json.loads(next(c for c in old['commands'] if c['label']=='A2-api')['stdout'])
        self.assertNotEqual(observed,old['expected_selected_api'])
        new = read('module-api-pilot.json.gz')
        self.assertEqual(len(new['commands']),12)
        self.assertEqual(new['status'],'passed-twelve-module-Source-check-api-pilot-only')
        for row in new['commands']:
            self.assertEqual(row['returncode'],0)
            if row['label'].endswith('api-full') or row['label'].endswith('api-selected'):
                expected = new['expected']['full' if row['label'].endswith('api-full') else 'selected']
                self.assertEqual(json.loads(row['stdout']),expected)


if __name__ == '__main__': unittest.main()
