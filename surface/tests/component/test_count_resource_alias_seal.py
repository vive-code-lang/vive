#!/usr/bin/env python3
"""Primitive seal unit data only: no primary report, language client or target run."""
from copy import deepcopy
from importlib import import_module
import unittest
from unittest.mock import patch

seal = import_module('surface.tests.resources.count-iteration.alias_seal')

def unit_fixture():
    """All values are synthetic non-language strings, not qualifying receipts."""
    bindings = dict(format='unit-binding-data-not-qualification', source_revision='unit-source-label',
        core_tools_built_from='unit-core-label', artifacts_relative='$UNIT_ROOT', limits='unit data only',
        tools=dict(unit='unit-tool'), tool_files={'unit-tool': [1, 2, 3, 4, 5]},
        environment=dict(VIVE_LOOP_PROFILE=None, ASAN_OPTIONS='unit-asan', UBSAN_OPTIONS='unit-ubsan'),
        source_objects={'unit-source.txt': 'unit-source-object'},
        helper_objects={'unit-helper.py': 'unit-helper-object'},
        fixture_objects=[dict(path='unit-input.txt', revision='unit-label', blob='unit-object', text='unit input\n')],
        primary=dict(role='unit attachment; never a primary report', identity=[1, 2, 3, 4, 5],
                     source_revision='unit-primary-label'),
        imported_products=[dict(unit='unit-attachment', role='not a generated client')],
        new_Source_emissions=0, new_nativeC_translations=0, coverage=dict(unit_actors=2),
        planned_actors=2, setup_git_end=3)
    plan = [dict(label=name, argv=['unit-tool', name], cwd='$UNIT_ROOT', timeout=30, kind='unit')
            for name in ('unit-alpha', 'unit-beta')]
    launchers = [['unit-python', 'unit-launcher', '--unit', *item['argv']] for item in plan]
    files = [dict(path='$UNIT_ROOT/input.unit', text='UNIT NON-LANGUAGE INPUT\n', mode='0644', role='unit-data'),
             dict(path='$UNIT_ROOT/projected.unit', text='UNIT NON-LANGUAGE PROJECTION\n', mode='0644', role='unit-data')]
    projections = [dict(original=files[0]['path'], path=files[1]['path'],
                        changes=['unit text change'], source_emission=False)]
    guards_git = [dict(argv=['unit-git', name], cwd='$UNIT_ROOT', timeout=30, outcome='completed',
                       returncode=0, stdout=text, stderr='')
                  for name, text in (('unit-head', 'unit-source-label\n'), ('unit-clean', ''))]
    setup = [*deepcopy(guards_git), dict(argv=['unit-git', 'unit-read'], cwd='$UNIT_ROOT',
        timeout=30, outcome='completed', returncode=0, stdout='unit object\n', stderr='')]
    phases = ['initial', 'before:unit-alpha', 'after:unit-alpha',
              'before:unit-beta', 'after:unit-beta', 'final']
    spans = [[0, 2], *[[3 + n*2, 5 + n*2] for n in range(5)]]
    cleanup_after = [dict(path='$UNIT_ROOT/unit-output.bin', after='unit-beta')]
    primary_checks = [dict(phase=phase, files=2) for phase in ('before', 'after')]
    data = deepcopy(bindings)
    data.update(status='unit-binding-sealed-not-qualified', failures=[], cleanup_errors=[],
        first_failure=None, remaining_outputs=[], files=deepcopy(files), projections=deepcopy(projections),
        primary_physical_checks=deepcopy(primary_checks),
        commands=[dict(**item, launcher_argv=deepcopy(launcher), outcome='completed', returncode=0,
                       stdout=item['label']+'\n', stderr='') for item, launcher in zip(plan, launchers)],
        git_commands=[*deepcopy(setup), *[deepcopy(row) for _ in range(5) for row in guards_git]],
        guards=[dict(phase=phase, first=span[0], last=span[1], protected=0 if n == 0 else 2)
                for n, (phase, span) in enumerate(zip(phases, spans))],
        cleanup=[dict(**cleanup_after[0], consumers=[], removed=True, absent=True, bytes=17,
                      allocated_bytes=512, process_inspections=[])],
        recovered_bytes=17, recovered_allocated_bytes=512)

    def check_unit_actors(commands, retained_files):
        seal.same(retained_files, files, 'unit file callback')
        for item, command in zip(plan, commands):
            seal.same(command['stdout'], item['label']+'\n', 'unit string callback')
            seal.same(command['stderr'], '', 'unit stderr callback')

    expected = dict(report_keys=sorted(data), sealed_status='unit-binding-sealed-not-qualified',
        bindings=deepcopy(bindings), files=deepcopy(files), projections=deepcopy(projections),
        primary_checks=deepcopy(primary_checks), plan=deepcopy(plan), launchers=deepcopy(launchers),
        setup_git=deepcopy(setup), guard_git=deepcopy(guards_git), protected_initial=0,
        protected_after_setup=2, cleanup_after=deepcopy(cleanup_after), check_actors=check_unit_actors)
    return data, expected


class SealBindingTests(unittest.TestCase):
    def rejects(self, mutate):
        data, expected = unit_fixture()
        mutate(data)
        with self.assertRaises((ValueError, KeyError)):
            seal.validate_seal(data, expected)

    def test_unit_binding_acceptance_is_not_language_qualification(self):
        data, expected = unit_fixture()
        self.assertIn('not-qualification', data['format'])
        self.assertIn('never a primary report', data['primary']['role'])
        with patch('builtins.open', side_effect=AssertionError('pure seal attempted IO')):
            self.assertTrue(seal.validate_seal(data, expected))

    def test_metadata_source_helpers_fixture_primary_tools_and_envelope(self):
        paths = [('source_revision',), ('core_tools_built_from',), ('artifacts_relative',), ('limits',),
                 ('source_objects', 'unit-source.txt'), ('helper_objects', 'unit-helper.py'),
                 ('fixture_objects', 0, 'text'), ('fixture_objects', 0, 'blob'),
                 ('primary', 'identity', 2), ('primary', 'source_revision'),
                 ('imported_products', 0, 'unit'), ('tools', 'unit'),
                 ('tool_files', 'unit-tool', 3), ('environment', 'ASAN_OPTIONS'),
                 ('environment', 'UBSAN_OPTIONS'), ('environment', 'VIVE_LOOP_PROFILE'),
                 ('coverage', 'unit_actors'), ('new_Source_emissions',), ('new_nativeC_translations',),
                 ('planned_actors',)]
        for parts in paths:
            with self.subTest(parts=parts):
                def change(data):
                    parent = data
                    for part in parts[:-1]: parent = parent[part]
                    parent[parts[-1]] = 'altered-unit-value'
                self.rejects(change)

    def test_report_scope_and_failure_state(self):
        for key, value in [('status', 'fake-pass'), ('failures', ['unit failure']),
                           ('cleanup_errors', ['unit cleanup failure']), ('first_failure', dict(unit=True)),
                           ('remaining_outputs', ['unit-output']), ('format', 'wrong-format')]:
            with self.subTest(key=key): self.rejects(lambda data: data.update({key: value}))
        self.rejects(lambda data: data.update(unreviewed_extra_field=True))
        self.rejects(lambda data: data.pop('limits'))

    def test_exact_file_and_projection_inventories(self):
        for field in ('path', 'text', 'mode', 'role'):
            with self.subTest(field=field):
                self.rejects(lambda data: data['files'][0].update({field: 'altered'}))
        self.rejects(lambda data: data['files'].pop())
        self.rejects(lambda data: data['files'].append(deepcopy(data['files'][0])))
        for field in ('original', 'path', 'changes', 'source_emission'):
            with self.subTest(field=field):
                self.rejects(lambda data: data['projections'][0].update({field: 'altered'}))
        self.rejects(lambda data: data['projections'].clear())
        self.rejects(lambda data: data['primary_physical_checks'][1].update(files=1))
        self.rejects(lambda data: data['primary_physical_checks'].reverse())

    def test_actor_identity_launcher_order_streams_and_strict_types(self):
        for key in ('label', 'argv', 'cwd', 'timeout', 'kind', 'launcher_argv', 'outcome', 'stdout', 'stderr'):
            with self.subTest(key=key):
                self.rejects(lambda data: data['commands'][0].update({key: 'altered'}))
        for value in (False, True, None, 1):
            with self.subTest(returncode=value):
                self.rejects(lambda data: data['commands'][0].update(returncode=value))
        self.rejects(lambda data: data['commands'].reverse())
        self.rejects(lambda data: data['commands'].pop())
        self.rejects(lambda data: data['commands'].append(deepcopy(data['commands'][0])))
        self.rejects(lambda data: data['commands'][0].update(unreviewed=True))

    def test_ordered_setup_git_and_every_guard_field(self):
        for key in ('argv', 'cwd', 'timeout', 'outcome', 'returncode', 'stdout', 'stderr'):
            with self.subTest(setup=key):
                self.rejects(lambda data: data['git_commands'][2].update({key: 'altered'}))
            with self.subTest(guard=key):
                self.rejects(lambda data: data['git_commands'][3].update({key: 'altered'}))
        for key in ('phase', 'first', 'last', 'protected'):
            with self.subTest(guard_record=key):
                self.rejects(lambda data: data['guards'][1].update({key: 'altered'}))
        self.rejects(lambda data: data['git_commands'].pop())
        self.rejects(lambda data: data['guards'].pop())
        self.rejects(lambda data: data.update(setup_git_end=2))

    def test_cleanup_identity_liveness_and_measurements(self):
        for key, value in [('path', 'different-unit-output'), ('after', 'unit-alpha'),
                           ('consumers', [123]), ('removed', False), ('absent', False),
                           ('bytes', 0), ('allocated_bytes', 0), ('process_inspections', 'altered')]:
            with self.subTest(key=key):
                self.rejects(lambda data: data['cleanup'][0].update({key: value}))
        for field in ('recovered_bytes', 'recovered_allocated_bytes'):
            with self.subTest(field=field): self.rejects(lambda data: data.update({field: 1}))
        self.rejects(lambda data: data['cleanup'][0].update(bytes=18))
        self.rejects(lambda data: data['cleanup'][0].update(unreviewed=True))
        self.rejects(lambda data: data['cleanup'].clear())

    def test_protected_service_fallback_records_cannot_hide_matches(self):
        good = dict(pid=123, identity='cmdline-fallback', matched=False)
        data, expected = unit_fixture()
        data['cleanup'][0]['process_inspections'] = [good]
        self.assertTrue(seal.validate_seal(data, expected))
        for key, value in [('pid', True), ('pid', 0), ('identity', 'unknown'), ('matched', True)]:
            with self.subTest(key=key, value=value):
                self.rejects(lambda item: item['cleanup'][0].update(process_inspections=[dict(good, **{key: value})]))
        self.rejects(lambda item: item['cleanup'][0].update(process_inspections=[good, good]))


if __name__ == '__main__':
    unittest.main()
