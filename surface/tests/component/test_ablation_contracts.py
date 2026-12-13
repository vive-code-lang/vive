"""Frozen-data/filesystem controls; no Source/Core/native/tokenizer execution."""
from copy import deepcopy
from importlib import import_module
from pathlib import Path
import tempfile
import unittest


contracts = import_module('surface.tests.host-ordering.algorithm.ablation.contracts')


class AblationContracts(unittest.TestCase):
    def test_exact_six_arm_strata_and_literal_edit_replay(self):
        self.assertEqual(contracts.ARM_IDS, ('A0', 'A1', 'A0M', 'A1M', 'A2', 'A3'))
        self.assertEqual(contracts.STRATA, {'legacy': ('A0', 'A1'), 'module': ('A0M', 'A1M', 'A2', 'A3')})
        self.assertTrue(contracts.verify_materialization())
        for arm in contracts.ARM_IDS:
            rows = contracts.arm_sources(arm)
            names = ['source.vive']
            if arm.endswith('M'):
                names.append('q.vive')
                self.assertEqual(rows[1]['text'], 'module q;\n')
            elif arm in ('A2', 'A3'):
                names.append('host_accessor_wrappers.vive')
                self.assertEqual(rows[1]['text'], contracts.frozen_text(contracts.WRAPPERS))
            self.assertEqual([row['name'] for row in rows], names)
            self.assertTrue(all(row['mode'] == '0644' and row['kind'] == 'regular-file' for row in rows))

    def test_independent_selected_fingerprints_and_legacy_full_privacy(self):
        for arm in contracts.STRATA['legacy']:
            selected = contracts.expected_api(arm)
            self.assertEqual(selected['fingerprint'], '60ad66be11250e1b6e70467af41535c793fca78f714318e0a8402b36cbb96f68')
            self.assertEqual(selected['domains'], {'Code': [0, 2]})
            full = contracts.expected_api(arm, selected=False)
            self.assertEqual(full['domains'], {'Count': [0, 4294967295], 'Code': [0, 2]})
            self.assertEqual(full['sums'], {'CountRead': [['Err', []], ['Ok', ['Count']]],
                'BitRead': [['Err', []], ['Ok', ['Bool']]], 'Reply': [['Err', ['Code']], ['Ok', ['Code']]]})
            self.assertNotEqual(full['fingerprint'], selected['fingerprint'])
        for arm in contracts.STRATA['module']:
            selected = contracts.expected_api(arm)
            self.assertEqual(selected['fingerprint'], '599acab08df482ecdda432d9b9ac3216ea9e9ec2e327c107ddf1e5a7f2b50b82')
            self.assertEqual(selected, contracts.expected_api(arm, selected=False))
            self.assertEqual(selected['domains'], {'host_algorithm.Code': [0, 2]})
            self.assertEqual(list(selected['functions']), ['run'])
            self.assertEqual(selected['functions']['run']['result'], 'host_algorithm.Reply')

    def test_every_returned_oracle_is_a_fresh_copy(self):
        api = contracts.expected_api('A2')
        api['hosts'][0]['fields'].clear()
        api['sums'].clear()
        self.assertTrue(contracts.expected_api('A2')['hosts'][0]['fields'])
        self.assertTrue(contracts.expected_api('A2')['sums'])
        rows = contracts.behavior_rows()
        rows[0]['expected']['code'] = 99
        self.assertEqual(contracts.behavior_rows()[0]['expected']['code'], 0)
        packet = contracts.load_contracts()
        packet['source_plan']['host_schema'].clear()
        self.assertEqual(len(contracts.load_contracts()['source_plan']['host_schema']), 4)
        sources = contracts.arm_sources('A0M')
        sources[1]['text'] = 'changed'
        self.assertEqual(contracts.arm_sources('A0M')[1]['text'], 'module q;\n')

    def test_literal_history_order_and_unchanged_carrier(self):
        original = contracts.behavior_rows()
        controlled = contracts.controlled_rows()
        self.assertEqual((len(original), len(controlled)), (36, 14))
        self.assertEqual(controlled[0]['id'], 'count-upper-bound')
        self.assertEqual(len([row for row in controlled if row['cohort'] == 'algorithm']), 13)
        shape = contracts.public_contract()
        self.assertEqual(shape['Count'], [0, 4294967295])
        self.assertEqual(shape['public_core']['ordinary_error'], {'ok': True, 'words': [0, 0], 'fault': None})
        self.assertEqual(shape['public_core']['domain_trap'], {'ok': False, 'words': [], 'fault': None})
        self.assertEqual(shape['public_core']['outputs'], ['fresh success-only word tag', 'fresh success-only word payload'])

    def test_closure_corruptions_refuse_without_assert_dependence(self):
        original = contracts.arm_sources('A2')
        variants = [[], original[:1], list(reversed(original)), original + [deepcopy(original[0])]]
        changed = deepcopy(original); changed[1]['text'] += '\n'; variants.append(changed)
        changed = deepcopy(original); changed[0]['revision'] = '0' * 40; variants.append(changed)
        changed = deepcopy(original); changed[0]['mode'] = '0755'; variants.append(changed)
        for rows in variants:
            with self.subTest(rows=rows), self.assertRaises(ValueError):
                contracts.validate_source_inventory('A2', rows)
        for bad in ('A4', None, 1):
            with self.assertRaises(ValueError):
                contracts.arm_sources(bad)
        with self.assertRaises(ValueError):
            contracts.expected_api('A0', selected=1)
        with self.assertRaises(ValueError):
            contracts.frozen_text('unregistered.vive')

    def test_json_duplicate_keys_are_not_silently_overwritten(self):
        with self.assertRaises(ValueError):
            contracts._unique_json('{"a":1,"a":2}')

    def test_runtime_plan_matches_source_paths_and_strata(self):
        packet = contracts.load_contracts()
        self.assertEqual(packet['runtime_plan']['checkpoints'][0]['actors'], 979)
        self.assertEqual([row['id'] for row in packet['runtime_plan']['arms']], list(contracts.ARM_IDS))
        self.assertEqual(contracts.FREEZES[contracts.RUNTIME_PLAN], '0bc7fcf5ae96c3d4a1d44e376cb7b2a1793d62a0')
        self.assertEqual([row['path'] for row in contracts.provider_sources()], [contracts.PROVIDER, contracts.HOST])

    def test_real_frozen_files_and_owned_filesystem_corruptions(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            rows = contracts.arm_sources('A0M')
            common = [contracts._record(path, path) for path in (contracts.PROVIDER, contracts.HOST, contracts.WRAPPERS)]
            paired = contracts.arm_sources('A3')
            for row in rows + paired + common:
                path = root / row['path']
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(row['text']); path.chmod(0o644)
            self.assertEqual(contracts.validate_materialization('A3', root), paired)
            self.assertEqual(contracts.validate_materialization('A0M', root), rows)
            marker = root / rows[1]['path']
            marker.chmod(0o600)
            with self.assertRaises(ValueError): contracts.validate_materialization('A0M', root)
            marker.chmod(0o644); marker.write_text('module changed;\n')
            with self.assertRaises(ValueError): contracts.validate_materialization('A0M', root)
            marker.write_text(rows[1]['text'])
            replacement = marker.parent / 'equal-content'
            replacement.write_text(rows[1]['text']); replacement.chmod(0o644)
            marker.unlink(); marker.symlink_to(replacement.name)
            with self.assertRaises(ValueError): contracts.validate_materialization('A0M', root)

    def test_equal_content_parent_symlink_and_crlf_are_refused(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            row = contracts.arm_sources('A1')[0]
            logical = root / row['path']
            logical.parent.mkdir(parents=True)
            logical.write_bytes(row['text'].replace('\n', '\r\n').encode()); logical.chmod(0o644)
            with self.assertRaises(ValueError): contracts._filesystem_record(root, row)
            logical.write_bytes(row['text'].encode())
            moved = logical.parent.with_name('moved')
            logical.parent.rename(moved)
            logical.parent.symlink_to(moved.name, target_is_directory=True)
            with self.assertRaises(ValueError): contracts._filesystem_record(root, row)


if __name__ == '__main__':
    unittest.main()
