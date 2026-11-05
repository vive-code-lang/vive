#!/usr/bin/env python3
"""Harness-only planner/seal unit records; no Source/Core/client execution."""
from importlib import import_module
import subprocess
from copy import deepcopy
import json
from pathlib import Path
import unittest


module = import_module('surface.tests.resources.count-iteration.normal_tools')
namespace = {name: getattr(module, name) for name in ('require', 'declared_stages', 'seal_report')}
ROOT = Path(__file__).resolve().parents[3]


def unit_records():
    """Synthetic stream tokens and attachments, never qualification evidence."""
    stages = namespace['declared_stages']({})
    commands = [dict(label=label, argv=['UNIT_TOOL', label], cwd='UNIT_CWD', timeout=1,
        launcher_argv=['UNIT_LAUNCHER', label], outcome='completed', returncode=code,
        stdout='UNIT STREAM; NOT A CLIENT RESULT', stderr='UNIT DIAGNOSTIC TOKEN') for label, code in stages]
    declared = [{key: value for key, value in row.items() if key in
                ('label', 'argv', 'cwd', 'timeout', 'launcher_argv', 'returncode')} for row in commands]
    data = dict(format='harness-only-unit-records-not-qualification', unit_scope='no Source/Core/primary/client',
        status='awaiting-normal-tools-seal', failures=[], first_failure=None, remaining_outputs=[],
        commands=commands, git_commands=['UNIT GIT TOKEN'], guards=['UNIT GUARD TOKEN'],
        files=['UNIT FILE TOKEN'], projections=['UNIT PROJECTION TOKEN']*4,
        mutations=['UNIT MUTATION TOKEN']*10, editor_snapshots=['UNIT EDIT TOKEN'],
        checks=['UNIT CHECK TOKEN'], cleanup=[dict(path='UNIT_OUTPUT_'+str(i), after='UNIT_LAST_CONSUMER',
            removed=True, absent=True, consumers=[], bytes=1) for i in range(12)], recovered_allocated_bytes=12)
    trusted = dict(keys=sorted(data), metadata={key: data[key] for key in ('format', 'unit_scope')},
                   stages=stages, declared_commands=declared)
    for key in ('commands', 'git_commands', 'guards', 'files', 'projections', 'mutations',
                'editor_snapshots', 'checks', 'cleanup', 'recovered_allocated_bytes'): trusted[key] = deepcopy(data[key])
    return data, trusted


class HarnessOnly(unittest.TestCase):
    def reject(self, mutate):
        data, trusted = unit_records(); mutate(data)
        with self.assertRaises(ValueError): namespace['seal_report'](data, trusted)

    def test_case_matches_the_preexecution_freeze(self):
        expected = subprocess.run(['git', 'show', '79fbadbf632e1690022eac6287197f2a35f58764:' + module.CASE],
                                  cwd=ROOT, capture_output=True, check=True).stdout
        self.assertEqual((ROOT / module.CASE).read_bytes(), expected)

    def test_declared_program_has_160_unique_stages(self):
        stages = namespace['declared_stages']({})
        self.assertEqual(len(stages), 160)
        self.assertEqual(len(set(label for label, _ in stages)), 160)
        self.assertEqual(sum(label.endswith('-Reference') for label, _ in stages), 4)
        self.assertEqual(sum(label.endswith('-native') for label, _ in stages), 12)
        self.assertEqual(sum(label.endswith('-build') for label, _ in stages), 14)  # 12 real builds + two refused rich-build calls.

    def test_explicitly_non_language_primitive_integrity(self):
        data, trusted = unit_records()
        self.assertIn('not-qualification', data['format'])
        self.assertTrue(namespace['seal_report'](data, trusted))

    def test_actor_identity_stream_and_order_changes_fail(self):
        for key in ('label', 'argv', 'cwd', 'timeout', 'launcher_argv', 'returncode', 'stdout', 'stderr', 'outcome'):
            with self.subTest(key=key): self.reject(lambda data: data['commands'][0].update({key: 'ALTERED'}))
        self.reject(lambda data: data['commands'].reverse())
        self.reject(lambda data: data['commands'].pop())

    def test_loaded_metadata_inventory_and_failure_cannot_pass(self):
        self.reject(lambda data: data.update(format='ALTERED'))
        self.reject(lambda data: data.update(unreviewed=True))
        self.reject(lambda data: data.update(status='fake-passed'))
        self.reject(lambda data: data.update(failures=['UNIT FAILURE']))
        self.reject(lambda data: data.update(first_failure=dict(unit=True)))

    def test_binding_and_inventory_changes_fail(self):
        for key in ('git_commands', 'guards', 'files', 'projections', 'mutations', 'editor_snapshots', 'checks'):
            with self.subTest(key=key): self.reject(lambda data: data[key].append('ALTERED'))

    def test_cleanup_changes_fail(self):
        for key, value in [('path', 'ALTERED'), ('after', 'ALTERED'), ('removed', False),
                           ('absent', False), ('consumers', [1]), ('bytes', 0)]:
            with self.subTest(key=key): self.reject(lambda data: data['cleanup'][0].update({key: value}))
        self.reject(lambda data: data.update(remaining_outputs=['UNIT OUTPUT']))


if __name__ == '__main__': unittest.main()
