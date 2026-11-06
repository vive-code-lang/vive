#!/usr/bin/env python3
"""Corrupt a completed saved receipt in memory; no language actors are launched."""
import argparse
from copy import deepcopy
import importlib.util
import json
from pathlib import Path
import sys
import unittest

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location('r2_saved_receipt_audit', HERE / 'audit.py')
audit = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = audit
spec.loader.exec_module(audit)


class Corruptions(unittest.TestCase):
    """Every positive basis is first checked from the real completed artifact tree.

    Mutations are counterfeits, never application expectations. Exact literals and
    command plans still come from the pinned declaration/semantic sources.
    """
    @classmethod
    def setUpClass(cls):
        cls.data, cls.captured = audit.read_receipt(ARGS.report, ARGS.artifacts, ARGS.origin_root)
        cls.result = audit.audit(cls.data, cls.captured, ARGS.origin_root)

    def reject(self, change, message):
        data = deepcopy(self.data)
        change(data)
        with self.assertRaisesRegex(ValueError, message):
            audit.audit(data, self.captured, ARGS.origin_root)

    def raw(self, data, predicate, change):
        command = next(c for c in data['commands'] if c['kind'] == 'native' and predicate(audit.decode(c['stdout'])))
        value = audit.decode(command['stdout']); change(value)
        command['stdout'] = json.dumps(value)
        # Change the redundant observer ledger too: this must fail the frozen
        # raw literal comparison rather than just detect inconsistent copies.
        observed = next(o for o in data['observations'] if o['backend'] == 'native' and
            command['label'] == o['unit'] + '-' + o['mode'] + '-' + o['case'])
        observed['actual_raw'] = value

    def test_live_and_failed_reports(self):
        for status in ('running', 'failed-primary39-count-scope-runtime'):
            with self.subTest(status=status):
                self.reject(lambda d: d.update(status=status), 'live/failed')
        self.reject(lambda d: d.update(first_failure={'stage':'invented'}), 'retains failure')

    def test_missing_actor(self):
        self.reject(lambda d: d['commands'].pop(), 'missing/unvalidated actor')
        self.reject(lambda d: d['validated_stages'].pop(), 'missing/unvalidated actor')

    def test_process_failure(self):
        def alter(d):
            next(c for c in d['commands'] if c['kind'] == 'native')['returncode'] = 1
        self.reject(alter, 'process outcome changed')

    def test_policy_literal(self):
        def alter(d):
            command = next(c for c in d['commands'] if c['kind'] == 'Reference' and
                any(v['ok'] for v in map(audit.decode,c['stdout'].splitlines())))
            values = list(map(audit.decode,command['stdout'].splitlines()))
            next(v for v in values if v['ok'])['words'][-1] ^= 1
            command['stdout'] = '\n'.join(map(json.dumps, values)) + '\n'
        self.reject(alter, 'Reference error/policy/Fault changed')

    def test_physical_identity(self):
        self.reject(lambda d: self.raw(d, lambda v: v['acquisitions'] == 1,
            lambda v: v['physical'].update(logical_native_token=2)), 'raw physical/event')
        self.reject(lambda d: self.raw(d, lambda v: v['acquisitions'] == 1,
            lambda v: v['physical'].update(read_and_close_use_exact_opened_file=False)), 'raw physical/event')

    def test_false_writes(self):
        self.reject(lambda d: self.raw(d, lambda v: not v['ok'],
            lambda v: v['outputs_after'].__setitem__(0,0)), 'raw physical/event')

    def test_event_order_and_unknown_lease_prefix(self):
        self.reject(lambda d: self.raw(d, lambda v: len(v['events']) > 1,
            lambda v: v['events'].reverse()), 'raw physical/event')
        def alter(d):
            unit = next(o['unit'] for o in d['observations'] if o['backend'] == 'native' and o['provider'] == 'lease')
            command = next(c for c in d['commands'] if c['kind'] == 'native' and c['label'].startswith(unit+'-'))
            value = audit.decode(command['stdout']); value['events'][0] = 'unknown-lease:0'
            command['stdout'] = json.dumps(value)
        self.reject(alter, 'raw physical/event')

    def test_exact_grants(self):
        self.reject(lambda d: d['grant_refusals'].pop(), 'grant refusals omitted')
        def alter(d):
            command = next(c for c in d['commands'] if c['kind'] == 'export')
            command['argv'][-1] = '$RUN_ROOT/sources/reader-keep.vive'
        self.reject(alter, 'actor identity/cwd changed')

    def test_retirement(self):
        self.reject(lambda d: d['cleanup'].pop(), 'retirement missing/unsafe')
        self.reject(lambda d: d['cleanup'][0].update(consumers=[123]), 'retirement missing/unsafe')
        self.reject(lambda d: d['cleanup'][0].update(after='wrong-actor'), 'retirement missing/unsafe')

    def test_import_only_projection(self):
        self.reject(lambda d: d['projections'][0].update(fresh_Source_product=False), 'projection ledger changed')
        def alter(d):
            path = d['projections'][0]['projected']
            next(f for f in d['files'] if f['path'] == path)['text'] += '# counterfeit non-import body\n'
        self.reject(alter, 'projection changed non-import')
        self.reject(lambda d: d['raw_leaf_projections'].pop(), 'raw leaf reversible projection ledger changed')

    def test_source_and_tools_provenance(self):
        self.reject(lambda d: d.update(source_revision='0'*40), 'different producing Source/Core')
        self.reject(lambda d: d['source_inputs'].pop(), 'source input inventory changed')
        self.reject(lambda d: d['source_inputs'][0].update(blob='0'*40), 'source blob provenance changed')
        self.reject(lambda d: d['tool_files'].pop(next(iter(d['tool_files']))), 'tool identity inventory changed')
        self.reject(lambda d: d['guards'].pop(), 'missing/reordered Source/tool guards')

    def test_exact_abi_and_source_map_payload_routes(self):
        def abi(d):
            command = next(c for c in d['commands'] if c['kind'] == 'snapshot' and
                any(p['name'] == 'surface_export' for p in audit.decode(c['stdout'])['interface']['procedures']))
            value = audit.decode(command['stdout'])
            selected = next(p for p in value['interface']['procedures'] if p['name'] == 'surface_export')
            selected['formals'][-1]['err'] = True
            command['stdout'] = json.dumps(value)
        self.reject(abi, 'changed word/Result callable ABI')
        def marker(d):
            command = next(c for c in d['commands'] if c['kind'] == 'snapshot' and
                c['label'].endswith('-inline-snapshot'))
            value = audit.decode(command['stdout'])
            selected = next(p for p in value['interface']['procedures'] if p['name'] == 'surface_export')
            selected['formals'][0].pop('valueInput')
            command['stdout'] = json.dumps(value)
        self.reject(marker, 'Source value-input marker changed')
        def route(d):
            fact = d['payload_products'][0]['actual'][0]
            path = '$RUN_ROOT/units/' + d['payload_products'][0]['unit'] + '/source-map.json'
            row = next(f for f in d['files'] if f['path'] == path)
            value = audit.decode(row['text'])
            value['mappings'] = [m for m in value['mappings'] if m['core_line'] != fact['line']]
            row['text'] = json.dumps(value)
        self.reject(route, 'missing original provider-call span')

    def test_physical_artifact_and_prerequisite(self):
        data = deepcopy(self.data); data['files'][0]['text'] += '# counterfeit physical bytes\n'
        with self.assertRaisesRegex(ValueError, 'retained artifact bytes differ'):
            audit.physical_files(data, ARGS.artifacts, ARGS.origin_root)
        captured = dict(self.captured)
        captured['$RUN_ROOT/prerequisites/Lease-raw-qualified.json'] = '{}'
        with self.assertRaisesRegex(ValueError, 'Lease raw-leaf prerequisite absent'):
            audit.audit(self.data, captured, ARGS.origin_root)


def main():
    global ARGS
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('report','artifacts','origin-root'):
        parser.add_argument('--'+name, required=name != 'origin-root', type=Path,
            default=audit.ROOT if name == 'origin-root' else None)
    ARGS = parser.parse_args()
    ARGS.report=ARGS.report.absolute(); ARGS.artifacts=ARGS.artifacts.absolute(); ARGS.origin_root=ARGS.origin_root.absolute()
    suite=unittest.defaultTestLoader.loadTestsFromTestCase(Corruptions)
    result=unittest.TextTestRunner(verbosity=2).run(suite)
    if not result.wasSuccessful(): raise SystemExit(1)


if __name__ == '__main__': main()
