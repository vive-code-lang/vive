"""Pure receiver controls using explicitly synthetic transcripts, not execution.

No Source compiler, Core, Rust compiler or runtime is invoked. The synthetic
passing transcript exercises receipt completeness and literal projection only;
it is not retained language-qualification evidence or authenticated tool output.
"""
from copy import deepcopy
from importlib import import_module
import json
from pathlib import Path
import unittest
from unittest.mock import patch

runner = import_module('surface.tests.host-ordering.run_source_runtime')
HERE = Path(__file__).resolve().parents[1] / 'host-ordering'
PLAN, BEHAVIOR, PROVIDERS = [json.loads((HERE / name).read_text()) for name in
                            ('source-plan.json', 'behavior.json', 'provider-cases.json')]
REVISION, BUILD = '1' * 40, '2' * 40
OBJECTS = {name: format(index + 3, '040x') for index, name in enumerate(runner.TREES)}


def literal(row, unit):
    """Test-fixture projection directly from earlier Source outcome literals."""
    outcome = row['source']
    if outcome['outcome'] == 'result-domain-trap':
        return {'ok': False, 'words': []}
    if unit['outputs'] == 1:
        return {'ok': True, 'words': [1 if outcome['payload'][0] else 0]}
    return {'ok': True, 'words': [0 if outcome['outcome'] == 'err' else 1, outcome['payload'][0]]}


def host_interface(unit=None):
    nominals = [dict(name=row['name'], hostView=True, params=[], resource=False, hostOwned=False,
                    anchor=None, constructible=True, fields=[dict(name=f['name'], ty=deepcopy(f['type']))
                    for f in row['fields']]) for row in PLAN['host_schema']]
    formals = []
    if unit is not None:
        formals = [dict(name='root' + str(i), ty={'kind': 'host-record', 'name': name}, entry=True,
                        ok=True, err=True, loanFrom=None, valueInput=True) for i, name in enumerate(unit['input_records'])]
        formals += [dict(name='out' + str(i), ty={'kind': 'word'}, entry=False, ok=True, err=False, loanFrom=None)
                    for i in range(unit['outputs'])]
    return dict(nominals=nominals, procedures=[] if unit is None else [
        dict(name='surface_export', params=[], keyParams=[], orderParams=[], formals=formals)])


def transcript():
    """Build an artificial complete transcript without invoking any compiler."""
    units = runner.build_units(PLAN, BEHAVIOR, PROVIDERS)
    data = dict(status=runner.PASSED, source_revision=REVISION, core_tools_built_from=BUILD,
                source_trees=deepcopy(OBJECTS), artifacts_relative='.local/synthetic-host-runtime',
                source_execution=True, reference_execution=True, native_execution=True,
                contracts=dict(plan=deepcopy(PLAN), behavior=deepcopy(BEHAVIOR), providers=deepcopy(PROVIDERS)),
                freezes=[dict(path=p, revision=v) for p, v in runner.FREEZES.items()],
                coverage=deepcopy(runner.COUNTS), tools=dict(python='/test/python', lake='/test/lake', rustc='/test/rustc',
                target='x86_64-unknown-linux-gnu', rustc_verbose='rustc synthetic\nhost: x86_64-unknown-linux-gnu\n',
                rustc_cfg=['target_pointer_width="64"']), commands=[], providers=[], cases=[], subjects=[], observations=[],
                git_commands=[], cleanup=[], recovered_allocated_bytes=0)

    def command(label, argv, value='', cwd='$VIVE_ROOT'):
        data['commands'].append(dict(label=label, argv=argv, cwd=cwd, returncode=0, stdout=value, stderr=''))

    command('lean-version', ['/test/lake', 'env', 'lean', '--version'], 'Lean (version synthetic)\n', '$VIVE_ROOT/core')
    command('rustc-version', ['/test/rustc', '-vV'], data['tools']['rustc_verbose'])
    command('rustc-target-cfg', ['/test/rustc', '--print', 'cfg', '--target', data['tools']['target']], 'target_pointer_width="64"\n')
    for identity in ('ordering', 'controls'):
        source = '$VIVE_ROOT/' + PLAN['providers'][identity]['source']
        snapshot = dict(version=1, entry=source, sources=runner.provider_sources(identity, PLAN), interface=host_interface())
        data['providers'].append(dict(id=identity, before=snapshot, after=deepcopy(snapshot)))
        command(identity + '-admit', ['$VIVE_ROOT/core/.lake/build/bin/vive', 'check', source], 'checked synthetic\n')
        command(identity + '-snapshot-before', ['$VIVE_ROOT/core/.lake/build/bin/declarations', '--snapshot', source], json.dumps(snapshot))
    seen = set()
    for unit in units:
        base = '$RUN_ROOT/' + unit['case']; directory = base + '/' + unit['style']
        options = ['--core-library', '$VIVE_ROOT/' + PLAN['providers'][unit['provider']]['source'],
                   '--core-query', 'compiled', '--lake', '/test/lake']
        if unit['case'] not in seen:
            seen.add(unit['case'])
            checked = dict(status='checked', profile='scalar-0-readonly-host', functions=2, core_admission='not-run')
            api = runner.expected_api(unit, PLAN)
            data['cases'].append(dict(id=unit['case'], files=unit['files'], check=checked, api=api))
            command(unit['case'] + '-check', ['/test/python', '$VIVE_ROOT/surface/vive', 'check', base + '/source.vive', *options], json.dumps(checked))
            command(unit['case'] + '-api', ['/test/python', '$VIVE_ROOT/surface/vive', 'api', base + '/source.vive', '--entry', 'run', *options], json.dumps(api))
        source = directory + '/generated.vive'
        command(unit['id'] + '-emit', ['/test/python', '$VIVE_ROOT/surface/vive', 'emit-core-export', base + '/source.vive',
                '--entry', 'run', '--calls', unit['style'], '--export-name', 'surface_export', '--output', source,
                '--map', directory + '/source-map.json', *options])
        core_text = '# Artificial source: not executed. ' + unit['id'] + '\n'
        snapshot = dict(version=1, entry=source, sources=[[source, core_text], *runner.provider_sources(unit['provider'], PLAN)],
                        interface=host_interface(unit))
        tape = runner.reference_inputs(unit)
        expected = [dict(id=row['id'], **literal(row, unit), fault=None, allocations=0, owners_created=0,
                         owners_released=[], elements_held=0, byte_regions=runner.transport.text_regions(offered['inputs']))
                    for row, offered in zip(unit['rows'], tape)]
        artifact = dict(id=unit['id'], shape={k: unit[k] for k in ('input_records', 'outputs', 'result')},
            generated_core=core_text, generated_rust='// Artificial Rust: not compiled.\n', observer=runner.render_observer(unit),
            snapshot=snapshot, source_map=dict(source='source.vive', mappings=[dict(core_line=1, line=1, column=1)]),
            reference_inputs=tape, reference_expected=deepcopy(expected), reference_actual=deepcopy(expected))
        data['subjects'].append(artifact)
        command(unit['id'] + '-admit', ['$VIVE_ROOT/core/.lake/build/bin/vive', 'check', source], 'checked synthetic\n')
        command(unit['id'] + '-snapshot', ['$VIVE_ROOT/core/.lake/build/bin/declarations', '--snapshot', source], json.dumps(snapshot))
        command(unit['id'] + '-reference', ['/test/lake', 'env', 'lean', '--run', '$VIVE_ROOT/surface/tests/host-ordering/HostReference.lean',
                source, directory + '/reference-inputs.json'], json.dumps(expected), '$VIVE_ROOT/core')
        command(unit['id'] + '-export', ['$VIVE_ROOT/core/.lake/build/bin/nativeRust', 'export', source, 'surface_export'],
                artifact['generated_rust'], '$VIVE_ROOT/core')
        for mode, flags in runner.MODES.items():
            binary = directory + '/' + mode + '.bin'
            command(unit['id'] + '-' + mode + '-build', ['/test/rustc', '--edition=2021', '--target', data['tools']['target'],
                    *flags, '-Dwarnings', directory + '/observer.rs', '-o', binary])
            for index, row in enumerate(unit['rows']):
                answer = dict(**literal(row, unit), allocations=dict(alloc=0, alloc_zeroed=0, realloc=0, dealloc=0), unchanged_input=True)
                data['observations'].append(dict(unit=unit['id'], mode=mode, id=row['id'], expected=deepcopy(answer),
                    actual=deepcopy(answer), inputs={key: row[key] for key in ('order', 'index') if key in row}))
                command(unit['id'] + '-' + mode + '-' + row['id'], [binary, str(index)], json.dumps(answer))
            data['cleanup'].append(dict(path=binary, removed=True, active_consumers=[], recovered_allocated_bytes=0))
    for row in data['providers']:
        source = '$VIVE_ROOT/' + PLAN['providers'][row['id']]['source']
        command(row['id'] + '-snapshot-after', ['$VIVE_ROOT/core/.lake/build/bin/declarations', '--snapshot', source], json.dumps(row['after']))
    for index, (argv, stdout) in enumerate(runner.git_obligations(data, units)):
        data['git_commands'].append(dict(label='git-' + str(index), argv=['git', *argv], cwd='$VIVE_ROOT',
                                         stdout=stdout, stderr='', returncode=0))
    return data


def synthetic_git(*argv):
    if argv[:2] == ('rev-parse', '--verify'):
        revision = argv[2].removesuffix('^{commit}')
        if revision in (REVISION, BUILD):
            return revision + '\n'
    if argv == ('diff', BUILD, REVISION, '--', 'core'):
        return ''
    if argv[0] == 'rev-parse' and argv[1].startswith(REVISION + ':'):
        return OBJECTS[argv[1].split(':', 1)[1]] + '\n'
    raise ValueError('unknown synthetic Git object')


class HostRuntimeReceiver(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.units = runner.build_units(PLAN, BEHAVIOR, PROVIDERS)
        cls.receipt = transcript()

    def validate(self, data):
        with patch.object(runner, 'git_read', side_effect=synthetic_git):
            return runner.validate_report(data, PLAN, BEHAVIOR, PROVIDERS)

    def test_complete_synthetic_receipt_has_exact_finite_coverage(self):
        self.assertEqual(self.validate(self.receipt), dict(source_cases=15, core_units=30, reference_observations=148,
                         exports=30, builds=60, native_observations=296, source=True, native=True))
        self.assertEqual((len(self.receipt['commands']), len(self.receipt['observations'])), (545, 296))

    def test_projection_preserves_error_zero_seven_guards_and_bool(self):
        for case, identity, expected in (
                ('first_desc7-guarded', 'first7-empty-error', {'ok': True, 'words': [0, 7]}),
                ('first_desc0-guarded', 'first0-empty-error-zero', {'ok': True, 'words': [0, 0]}),
                ('first_desc0-guarded', 'first0-false-is-success-zero', {'ok': True, 'words': [1, 0]}),
                ('ignore-valid-error7', 'first7-empty-error', {'ok': True, 'words': [1]}),
                ('ignore-wide-success', 'success-wide-empty', {'ok': False, 'words': []}),
                ('error_wide-allowed-by-domain', 'error-wide-empty', {'ok': True, 'words': [0, 256]})):
            unit = next(u for u in self.units if u['case'] == case)
            row = next(r for r in unit['rows'] if r['id'] == identity)
            with self.subTest(case=case): self.assertEqual(runner.project_source(row, unit), expected)

    def test_exact_source_types_and_semantic_subsets_are_independent(self):
        self.assertEqual([len(u['rows']) for u in self.units[:6]], [36, 36, 7, 7, 7, 7])
        for key, payload in (('unused_roots', [1]), ('first7_reply', [True])):
            plan = deepcopy(PLAN); plan['semantic_sets'][key][0]['source']['payload'] = payload
            with self.subTest(key=key), self.assertRaises(ValueError): runner.build_units(plan, BEHAVIOR, PROVIDERS)

    def test_observer_carriers_keep_lifetime_checks_and_have_no_answer_literals(self):
        named = runner.render_observer(self.units[0])
        boolean = runner.render_observer(next(u for u in self.units if u['case'] == 'unused-two-host-roots'))
        self.assertIn('fn checked_evaluate<\'call>', named)
        self.assertIn('let evaluate: fn(', named)
        self.assertIn('Option<(u64,u64)>', named)
        self.assertIn('Some((tag,value)) => publish', named)
        self.assertIn('Option<u64>', boolean)
        self.assertIn('Some(value) => publish(true,Some(value),None', boolean)
        self.assertNotIn('transmute', named + boolean)
        self.assertIn('String::from_utf8(vec![', named)

    def test_missing_duplicate_extra_or_failed_actor_commands_refuse(self):
        for kind in ('missing', 'duplicate', 'extra', 'failure', 'interrupt', 'stdout', 'stderr', 'argv', 'cwd'):
            data = deepcopy(self.receipt)
            row = data['commands'][-1]
            if kind == 'missing': data['commands'].pop()
            elif kind == 'duplicate': data['commands'].append(deepcopy(row))
            elif kind == 'extra': data['commands'].append(dict(row, label='unrelated'))
            elif kind == 'failure': row['returncode'] = 1
            elif kind == 'interrupt': row['outcome'] = 'TimeoutExpired'
            elif kind == 'stdout': row['stdout'] = None
            elif kind == 'stderr': row['stderr'] = None
            elif kind == 'argv': row['argv'][-1] = '$RUN_ROOT/unrelated.vive'
            else: row['cwd'] = '$RUN_ROOT'
            with self.subTest(kind=kind), self.assertRaises(ValueError): self.validate(data)

    def test_missing_or_duplicate_units_observations_and_source_cases_refuse(self):
        for key in ('subjects', 'observations', 'cases', 'providers'):
            for duplicate in (False, True):
                data = deepcopy(self.receipt)
                if duplicate: data[key].append(deepcopy(data[key][0]))
                else: data[key].pop()
                with self.subTest(key=key, duplicate=duplicate), self.assertRaises(ValueError): self.validate(data)

    def test_correlated_wrong_native_answers_allocator_or_input_observations_refuse(self):
        for kind in ('value', 'allocation', 'mutation'):
            data = deepcopy(self.receipt); row = data['observations'][0]
            for key in ('expected', 'actual'):
                if kind == 'value': row[key]['words'] = [1, 7]
                elif kind == 'allocation': row[key]['allocations']['alloc'] = 1
                else: row[key]['unchanged_input'] = False
            raw = next(c for c in data['commands'] if c['label'] == row['unit'] + '-' + row['mode'] + '-' + row['id'])
            raw['stdout'] = json.dumps(row['actual'])
            with self.subTest(kind=kind), self.assertRaises(ValueError): self.validate(data)

    def test_matching_wrong_reference_expected_actual_and_raw_cannot_replace_literals(self):
        data = deepcopy(self.receipt); artifact = data['subjects'][0]
        artifact['reference_expected'][0]['words'] = [1, 7]
        artifact['reference_actual'][0]['words'] = [1, 7]
        next(c for c in data['commands'] if c['label'] == artifact['id'] + '-reference')['stdout'] = json.dumps(artifact['reference_actual'])
        with self.assertRaises(ValueError): self.validate(data)

    def test_changed_provider_source_text_cannot_hide_in_matching_raw_snapshots(self):
        data = deepcopy(self.receipt)
        for provider in data['providers']:
            for phase in ('before', 'after'):
                provider[phase]['sources'][-1][1] += '\n# changed\n'
                next(c for c in data['commands'] if c['label'] == provider['id'] + '-snapshot-' + phase)['stdout'] = json.dumps(provider[phase])
        with self.assertRaises(ValueError): self.validate(data)

    def test_changed_core_masks_host_kinds_and_markers_refuse_correlated_snapshots(self):
        for kind in ('mask', 'type', 'marker'):
            data = deepcopy(self.receipt); artifact = data['subjects'][0]
            interface = artifact['snapshot']['interface']
            if kind == 'mask': interface['procedures'][0]['formals'][-1]['err'] = True
            elif kind == 'type': interface['procedures'][0]['formals'][0]['ty'] = {'kind': 'bytes'}
            else: interface['nominals'][0]['hostView'] = 1
            next(c for c in data['commands'] if c['label'] == artifact['id'] + '-snapshot')['stdout'] = json.dumps(artifact['snapshot'])
            with self.subTest(kind=kind), self.assertRaises(ValueError): self.validate(data)

    def test_source_api_schema_fingerprint_and_owned_artifacts_are_bound(self):
        for kind in ('api', 'source', 'core', 'rust', 'observer', 'tape', 'shape'):
            data = deepcopy(self.receipt); artifact = data['subjects'][0]
            if kind == 'api':
                row = data['cases'][0]; row['api']['hosts'][0]['fields'] = []
                next(c for c in data['commands'] if c['label'] == row['id'] + '-api')['stdout'] = json.dumps(row['api'])
            elif kind == 'source': data['cases'][0]['files']['source.vive'] += '// changed\n'
            elif kind == 'core': artifact['generated_core'] += '# changed\n'
            elif kind == 'rust': artifact['generated_rust'] += '// changed\n'
            elif kind == 'observer': artifact['observer'] += '// changed\n'
            elif kind == 'tape': artifact['reference_inputs'][0]['procedure'] = 'unrelated'
            else: artifact['shape']['outputs'] = 1
            with self.subTest(kind=kind), self.assertRaises(ValueError): self.validate(data)

    def test_git_guards_and_freezes_cannot_be_replaced_or_dropped(self):
        for kind in ('guard', 'missing', 'pin', 'tool', 'revision', 'trees', 'freeze'):
            data = deepcopy(self.receipt)
            if kind == 'guard': data['git_commands'][0]['argv'] = ['git', '--version']
            elif kind == 'missing': data['git_commands'].pop()
            elif kind == 'pin': data['freezes'][0]['revision'] = '0' * 40
            elif kind == 'tool': data['core_tools_built_from'] = '3' * 40
            elif kind == 'revision': data['source_revision'] = 'main'
            elif kind == 'trees': data['source_trees']['surface/compiler'] = '0' * 40
            else: data['contracts']['plan']['semantic_sets']['ordering_reply'][0]['source']['payload'] = [1]
            with self.subTest(kind=kind), self.assertRaises(ValueError): self.validate(data)

    def test_incomplete_status_counters_or_cleanup_never_qualify(self):
        for kind in ('failed', 'running', 'counter', 'missing', 'consumer', 'bytes'):
            data = deepcopy(self.receipt)
            if kind in ('failed', 'running'): data['status'] = kind
            elif kind == 'counter': data['coverage']['native_observations'] = 295
            elif kind == 'missing': data['cleanup'].pop()
            elif kind == 'consumer': data['cleanup'][0]['active_consumers'] = [123]
            else: data['recovered_allocated_bytes'] = 1
            with self.subTest(kind=kind), self.assertRaises(ValueError): self.validate(data)

    def test_duplicate_json_keys_fail_without_python_assertions(self):
        with self.assertRaises(ValueError): runner.decode('{"status":"failed","status":"passed"}')


if __name__ == '__main__':
    unittest.main()
