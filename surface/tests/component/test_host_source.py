"""Frozen Source expectations; these tests do not certify Core/native execution."""
from copy import deepcopy
import gzip
import json
from pathlib import Path
import re
import tempfile
import unittest

from surface.tests.native import Diagnostic, Provider, bind_inputs, export, load
from surface.tools.context import describe, inspect

ROOT = Path(__file__).resolve().parents[3]
HERE = ROOT/'surface/tests/host-ordering'
PLAN = json.loads((HERE/'source-plan.json').read_text())
BASELINE = json.loads(gzip.decompress((ROOT/'docs/research/results/host-source-baseline/baseline.json.gz').read_bytes()))
INTERFACES = {row['id']: row['before']['interface'] for row in BASELINE['providers']}
CODES = {'view': 'S_VIEW', 'signature': 'S_SIGNATURE', 'provider': 'S_LIBRARY',
         'host-kind': 'S_TYPE', 'type': 'S_TYPE', 'mixture': 'S_VIEW', 'view-storage': 'S_VIEW',
         'view-escape': 'S_UNSUPPORTED', 'host-variant-result': 'S_UNSUPPORTED',
         'view-window': 'S_VIEW', 'prototype': 'S_LIBRARY', 'visibility': 'S_LIBRARY'}


def write_case(case, directory, *, interface=None, normal=True):
    for name, text in case['files'].items():
        path = directory / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)
    if not case['provider']:
        return None
    data = deepcopy(INTERFACES[case['provider']] if interface is None else interface)
    source = ROOT / PLAN['providers'][case['provider']]['source']
    if normal:
        return Provider.for_source(source, data, directory)
    return Provider(source, data, directory, experimental_word_outcomes=True,
                    source_byte_bindings=True, source_span_bindings=True, experimental_byte_views=True)


def prepare(case, directory, *, interface=None, normal=True, profile='readonly-bytes'):
    library = write_case(case, directory, interface=interface, normal=normal)
    return load(directory / 'source.vive', library, source_profile=profile)


class HostSource(unittest.TestCase):
    def test_frozen_admissions_and_specific_refusal_categories(self):
        composed = {'explicit-Core-instance-alias', 'host-Bytes-disjoint-functions',
                    'host-Words-unreachable-import', 'three-host-roots'}
        causes = {'host-resource-declaration-mixture':'S_OPERATION', 'return-host-root':'S_TYPE',
                  'missing-host-annotation-on-view-helper':'S_INFERENCE'}
        for case in PLAN['cases']:
            with self.subTest(case=case['id']), tempfile.TemporaryDirectory() as temporary:
                if case['id'] in composed:
                    prepare(case, Path(temporary))
                elif case['candidate']['status'] == 'rejected':
                    with self.assertRaises(Diagnostic) as caught:
                        prepare(case, Path(temporary))
                    self.assertEqual(caught.exception.code, causes.get(case['id'], CODES[case['candidate']['category']]))
                else:
                    checked = prepare(case, Path(temporary))
                    self.assertEqual(checked.api(case['entry'])['profile'], case['expected_profile'])

    def test_both_emitters_forward_typed_val_roots_without_scalar_writes(self):
        for case in PLAN['cases']:
            if case['candidate']['status'] != 'checked': continue
            with self.subTest(case=case['id']), tempfile.TemporaryDirectory() as temporary:
                checked = prepare(case, Path(temporary))
                for strategy in ('inline', 'shared'):
                    core, mapping = export(checked, case['entry'], calls=strategy)
                    self.assertTrue(mapping)
                    if case['expected_profile'] != 'scalar-0-readonly-host': continue
                    self.assertTrue(core.startswith('import '))
                    # Slot identifiers are local to each Core procedure.
                    for procedure in re.split(r'(?m)^(?:private )?proc ', core)[1:]:
                        header, *body = procedure.splitlines()
                        roots = re.findall(r'\bval (\w+):(?:Order|Index)\b', header)
                        self.assertTrue(roots)
                        self.assertNotRegex(header, r'(?<!val )\bv\d+:(?:Order|Index)\b')
                        for line in body:
                            parts = line.split()
                            if parts and parts[0] in ('set', 'drop', 'clear', 'move'):
                                self.assertTrue(set(parts[1:]).isdisjoint(roots), line)

    def test_legacy_scalar_api_fingerprints_remain_exact(self):
        old = {row['id']: row['api'] for row in BASELINE['cases'] if row['baseline_expected'] == 'checked'}
        for case in PLAN['cases']:
            if not case.get('preserve_existing_api'): continue
            with self.subTest(case=case['id']), tempfile.TemporaryDirectory() as temporary:
                self.assertEqual(prepare(case, Path(temporary)).api(case['entry']), old[case['id']])

    def test_raw_capabilities_and_control_profile_cannot_grant_source_hosts(self):
        case = PLAN['cases'][0]
        for normal, profile, code in [(False, 'readonly-bytes', 'S_LIBRARY'),
                                      (True, 'control', 'S_UNSUPPORTED')]:
            with self.subTest(normal=normal, profile=profile), tempfile.TemporaryDirectory() as temporary:
                with self.assertRaises(Diagnostic) as caught:
                    prepare(case, Path(temporary), normal=normal, profile=profile)
                self.assertEqual(caught.exception.code, code)

    def test_frozen_malformed_marker_and_partial_schema_controls_refuse(self):
        for control in PLAN['authority_controls']:
            mutation = control.get('mutation')
            if mutation is None: continue
            data = deepcopy(INTERFACES['ordering'])
            row = next(r for r in data['nominals'] if r['name'] == mutation['record'])
            if mutation.get('operation') == 'omit declaration': data['nominals'].remove(row)
            elif mutation.get('operation') == 'omit': del row[mutation['field']]
            elif mutation.get('operation') == 'replace': row[mutation['field']] = mutation['value']
            else:
                row['constructible'] = False; row['fields'] = []
            with self.subTest(control=control['id']), tempfile.TemporaryDirectory() as temporary:
                with self.assertRaises(Diagnostic) as caught:
                    prepare(PLAN['cases'][0], Path(temporary), interface=data)
                self.assertEqual(caught.exception.code, 'S_TYPE')

    def test_selected_api_and_context_include_only_reachable_public_schema(self):
        case = deepcopy(PLAN['cases'][3])
        case['files']['source.vive'] = '''module selected;
pub only_order(view order:host Order)->Bool { return true; }
pub both(view order:host Order, view index:host Index)->Bool { return true; }
'''
        with tempfile.TemporaryDirectory() as temporary:
            checked = prepare(case, Path(temporary))
            api = checked.api('only_order')
            self.assertEqual(api['hosts'], PLAN['host_schema'][:2])
            self.assertEqual(checked.api()['hosts'], PLAN['host_schema'])
            self.assertEqual(api['functions']['only_order']['parameters'], [['order', {'host': 'Order'}]])
            self.assertEqual(api['functions']['only_order']['access'], {'order': 'view'})
            context = describe(checked, 'only_order')
            self.assertEqual(context['hosts'], PLAN['host_schema'][:2])
            self.assertEqual(context['functions']['only_order']['parameters'], [['order', {'host': 'Order'}, 'view']])
            self.assertNotIn(str(ROOT), json.dumps(api))
            data = deepcopy(INTERFACES['ordering'])
            next(r for r in data['nominals'] if r['name'] == 'Condition')['fields'][1]['ty'] = {'kind': 'word'}
            changed = prepare(case, Path(temporary), interface=data).api('only_order')
            self.assertNotEqual(changed['fingerprint'], api['fingerprint'])

    def test_unused_provider_collisions_are_rejected_for_default_and_named_exports(self):
        case = PLAN['cases'][3]; data = deepcopy(INTERFACES['ordering'])
        data['procedures'].append(dict(name='surface_export', params=[], keyParams=[], orderParams=[], formals=[]))
        with tempfile.TemporaryDirectory() as temporary:
            checked = prepare(case, Path(temporary), interface=data)
            for emit in (lambda: export(checked, case['entry']),
                         lambda: export(checked, case['entry'], calls='shared'),
                         lambda: export(checked, case['entry'], export_name='ordering_host')):
                with self.assertRaisesRegex(RuntimeError, 'collides with a public Core provider procedure'):
                    emit()

    def test_source_and_auto_context_retain_the_advertised_host_contracts(self):
        case = deepcopy(PLAN['cases'][3])
        case['files']['source.vive'] = '''module selected;
pub only_order(view order:host Order)->Bool { return true; }
pub both(view order:host Order, view index:host Index)->Bool { return true; }
'''
        with tempfile.TemporaryDirectory() as temporary:
            directory = Path(temporary)
            library = write_case(case, directory)
            for format in ('source', 'auto'):
                reply = inspect(directory/'source.vive', 'only_order', library=library,
                                output_format=format)
                self.assertIn('hosts', reply)
                self.assertEqual(reply['hosts'], PLAN['host_schema'] if reply.get('format') == 'source'
                                 else PLAN['host_schema'][:2])

    def test_standalone_host_source_is_rejected_before_emission(self):
        for case in (PLAN['cases'][0], PLAN['cases'][3]):
            with self.subTest(case=case['id']), tempfile.TemporaryDirectory() as temporary:
                checked = prepare(case, Path(temporary))
                with self.assertRaises(Diagnostic) as caught:
                    bind_inputs(checked, case['entry'], [])
                self.assertEqual(caught.exception.code, 'S_VIEW')

    def test_additional_alias_control_rejects_reusing_one_root_for_two_formals(self):
        # This informed extra boundary does not modify the frozen062c cohort.
        data = deepcopy(INTERFACES['ordering'])
        proc = next(p for p in data['procedures'] if p['name'] == 'ordering_host')
        proc['formals'][1]['ty'] = {'kind': 'host-record', 'name': 'Order'}
        case = deepcopy(PLAN['cases'][0])
        case['files']['source.vive'] = '''module aliases;
pub domain Code=0..2;
pub sum Reply { Err(Code), Ok(Code) }
ordering_host(view order:host Order, view index:host Order)->Reply;
pub run(view order:host Order)->Reply { return ordering_host(order, order); }
'''
        with tempfile.TemporaryDirectory() as temporary:
            with self.assertRaises(Diagnostic) as caught:
                prepare(case, Path(temporary), interface=data)
            self.assertEqual(caught.exception.code, 'S_VIEW')


if __name__ == '__main__':
    unittest.main()
