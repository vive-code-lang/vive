"""Synthetic mutation receipts and textual anchors; no new language execution.

The archived functional receipt is read as an existing prerequisite. New actor
outputs below are explicitly artificial and never qualify a mutation campaign.
No Source/Core/Rust compiler or Reference/native program is invoked.
"""
from copy import deepcopy
from contextlib import redirect_stderr
from functools import cache
import gzip
from importlib import import_module
import io
import json
from pathlib import Path
import posixpath
import tempfile
import unittest
from unittest.mock import patch

evidence = import_module('surface.tests.host-ordering.source_mutation_evidence')
runner = import_module('surface.tests.host-ordering.run_source_mutations')
ROOT = Path(__file__).resolve().parents[3]
REVISION, BUILD = '1' * 40, '2' * 40


def transcript(contracts, functional):
    """Build fake new actors around previously retained textual anchor fixtures."""
    units, specs = evidence.build_units(contracts), evidence.build_mutants(contracts)
    objects = {p: format(i + 100, '040x') for i, p in enumerate(evidence.dependencies(contracts))}
    objects.update({r['path']: r['object'] for r in contracts['review']['equal_executed_dependencies']})
    objects['core'] = contracts['review']['required_mutation_core_tree']
    data = dict(status=evidence.PASSED, coverage=deepcopy(evidence.COUNTS), contracts=deepcopy(contracts),
                source_revision=REVISION, core_tools_built_from=BUILD, artifacts_relative='.local/synthetic-mutations',
                source_objects=objects, environment=deepcopy(evidence.ENVIRONMENT),
                initializers_before=[dict(path=r['path'], present=False) for r in contracts['review']['package_initializers']],
                initializers_after=[dict(path=r['path'], present=False) for r in contracts['review']['package_initializers']],
                freezes=[dict(path=p, revision=r) for p, r in evidence.FREEZES.items()], functional=deepcopy(functional),
                functional_validation=evidence.validate_functional(functional, contracts),
                tools=dict(python='/synthetic/python', lake='/synthetic/lake', rustc='/synthetic/rustc', target=functional['tools']['target']),
                commands=[], git_commands=[], cases=[], providers=[], originals=[], mutants=[], observations=[],
                cleanup=[], recovered_allocated_bytes=0, artifacts_verified=True)

    def command(label, argv, stdout='', stderr='', code=0, cwd='$VIVE_ROOT'):
        data['commands'].append(dict(label=label, argv=argv, cwd=cwd, returncode=code, stdout=stdout, stderr=stderr))

    old_commands = {r['label']: r for r in functional['commands']}
    command('lean-version', ['/synthetic/lake', 'env', 'lean', '--version'], old_commands['lean-version']['stdout'], cwd='$VIVE_ROOT/core')
    command('rustc-version', ['/synthetic/rustc', '-vV'], functional['tools']['rustc_verbose'])
    command('rustc-target-cfg', ['/synthetic/rustc', '--print', 'cfg', '--target', data['tools']['target']],
            '\n'.join(functional['tools']['rustc_cfg']) + '\n')
    source_plan = contracts['source_plan']
    for identity in ('ordering', 'controls'):
        source = '$VIVE_ROOT/' + source_plan['providers'][identity]['source']
        provider = deepcopy(next(p for p in functional['providers'] if p['id'] == identity))
        data['providers'].append(provider)
        command(identity + '-admit', ['$VIVE_ROOT/core/.lake/build/bin/vive', 'check', source], 'checked synthetic\n')
        command(identity + '-snapshot-before', ['$VIVE_ROOT/core/.lake/build/bin/declarations', '--snapshot', source], json.dumps(provider['before']))
    old_subjects = {r['id']: r for r in functional['subjects']}
    semantic_units = {m['unit'] for m in specs if m['category'] == 'semantic'}
    seen = set()
    for unit in units:
        base = '$RUN_ROOT/' + unit['case']; directory = '$RUN_ROOT/' + unit['id']; source = directory + '/generated.vive'
        provider = '$VIVE_ROOT/' + source_plan['providers'][unit['provider']]['source']
        options = ['--core-library', provider, '--core-query', 'compiled', '--lake', '/synthetic/lake']
        if unit['case'] not in seen:
            seen.add(unit['case']); checked = dict(status='checked', profile='scalar-0-readonly-host', functions=2, core_admission='not-run')
            api = evidence.runtime.expected_api(unit, source_plan)
            data['cases'].append(dict(id=unit['case'], files=deepcopy(unit['files']), check=checked, api=api))
            command(unit['case'] + '-check', ['/synthetic/python', '$VIVE_ROOT/surface/vive', 'check', base + '/source.vive', *options], json.dumps(checked))
            command(unit['case'] + '-api', ['/synthetic/python', '$VIVE_ROOT/surface/vive', 'api', base + '/source.vive', '--entry', 'run', *options], json.dumps(api))
        command(unit['id'] + '-emit', ['/synthetic/python', '$VIVE_ROOT/surface/vive', 'emit-core-export', base + '/source.vive', '--entry', 'run',
                '--calls', unit['style'], '--export-name', 'surface_export', '--output', source, '--map', directory + '/source-map.json', *options])
        prior = old_subjects[unit['id']]
        # Only fixture relocation is adapted; this is not a fresh emission.
        old_import = prior['generated_core'].splitlines()[0]
        target = '/vive/' + source_plan['providers'][unit['provider']]['source']
        current = '/vive/' + data['artifacts_relative'] + '/' + unit['id']
        core = prior['generated_core'].replace(old_import, 'import ' + posixpath.relpath(target, current), 1)
        snapshot = deepcopy(prior['snapshot']); snapshot['entry'] = source
        snapshot['sources'] = [[source, core], *evidence.runtime.provider_sources(unit['provider'], source_plan)]
        original = dict(id=unit['id'], core=core, snapshot=snapshot, source_map=deepcopy(prior['source_map']),
                        imports=evidence.imports(core, source, data['artifacts_relative']))
        data['originals'].append(original)
        command(unit['id'] + '-admit', ['$VIVE_ROOT/core/.lake/build/bin/vive', 'check', source], 'checked synthetic\n')
        command(unit['id'] + '-snapshot', ['$VIVE_ROOT/core/.lake/build/bin/declarations', '--snapshot', source], json.dumps(snapshot))
        if unit['id'] in semantic_units:
            original['rust'] = prior['generated_rust']
            command(unit['id'] + '-original-export', ['$VIVE_ROOT/core/.lake/build/bin/nativeRust', 'export', source, 'surface_export'], original['rust'], cwd='$VIVE_ROOT/core')
    originals = {r['id']: r for r in data['originals']}; unit_map = {u['id']: u for u in units}
    for spec in specs:
        unit = unit_map[spec['unit']]; original = originals[unit['id']]
        directory = '$RUN_ROOT/' + unit['id']; source = directory + '/' + spec['control']['id'] + '.vive'
        changed, edit = evidence.mutate(original['core'], original['snapshot']['interface'], spec, unit)
        artifact = dict(id=spec['id'], category=spec['category'], core=changed, edit=edit,
                        imports=evidence.imports(changed, source, data['artifacts_relative']))
        data['mutants'].append(artifact)
        if spec['category'] == 'nominal':
            artifact['diagnostic'] = 'Synthetic: expected Order, found Index\n'
            command(spec['id'] + '-refuse', ['$VIVE_ROOT/core/.lake/build/bin/vive', 'check', source], stderr=artifact['diagnostic'], code=1)
            continue
        snapshot = deepcopy(original['snapshot']); snapshot['entry'] = source; snapshot['sources'][0] = [source, changed]
        snapshot['interface'] = evidence.changed_interface(original['snapshot']['interface'], spec)
        artifact['snapshot'] = snapshot
        command(spec['id'] + '-admit', ['$VIVE_ROOT/core/.lake/build/bin/vive', 'check', source], 'checked synthetic\n')
        command(spec['id'] + '-snapshot', ['$VIVE_ROOT/core/.lake/build/bin/declarations', '--snapshot', source], json.dumps(snapshot))
        if spec['category'] == 'abi':
            continue
        rows = evidence.selected_rows(contracts, spec, unit); execution = directory + '/' + spec['control']['id']
        artifact['reference_inputs'] = evidence.reference_inputs(rows)
        # Independent projection from packet literal dictionaries; no mutant runs.
        reference = [dict(id=row['id'], **row['answer'], fault=None, allocations=0, owners_created=0, owners_released=[], elements_held=0,
            byte_regions=evidence.runtime.transport.text_regions(tape['inputs'])) for row, tape in zip(rows, artifact['reference_inputs'])]
        artifact['reference'] = reference
        command(spec['id'] + '-reference', ['/synthetic/lake', 'env', 'lean', '--run', '$VIVE_ROOT/surface/tests/host-ordering/HostReference.lean', source,
                execution + '/reference-inputs.json'], json.dumps(reference), cwd='$VIVE_ROOT/core')
        artifact['rust'] = '// Synthetic mutant Rust; never compiled.\n'
        artifact['observer'] = evidence.observer(unit, rows)
        command(spec['id'] + '-export', ['$VIVE_ROOT/core/.lake/build/bin/nativeRust', 'export', source, 'surface_export'], artifact['rust'], cwd='$VIVE_ROOT/core')
        binary = execution + '/O3.bin'
        command(spec['id'] + '-build', ['/synthetic/rustc', '--edition=2021', '--target', data['tools']['target'], '-C', 'opt-level=3',
                '-Dwarnings', execution + '/observer.rs', '-o', binary])
        for index, row in enumerate(rows):
            answer = dict(**row['answer'], allocations=dict(alloc=0, alloc_zeroed=0, realloc=0, dealloc=0), unchanged_input=True)
            command(spec['id'] + '-' + row['id'], [binary, str(index)], json.dumps(answer))
            data['observations'].append(dict(mutant=spec['id'], id=row['id'], role=row['role'],
                inputs={k: row[k] for k in ('order', 'index') if k in row}, original=row['original'], expected=deepcopy(answer), actual=deepcopy(answer)))
        data['cleanup'].append(dict(path=binary, removed=True, active_consumers=[], recovered_allocated_bytes=0))
    for provider in data['providers']:
        source = '$VIVE_ROOT/' + source_plan['providers'][provider['id']]['source']
        command(provider['id'] + '-snapshot-after', ['$VIVE_ROOT/core/.lake/build/bin/declarations', '--snapshot', source], json.dumps(provider['after']))
    for index, (argv, stdout) in enumerate(evidence.git_obligations(data, contracts)):
        data['git_commands'].append(dict(label='git-' + str(index), argv=['git', *argv], cwd='$VIVE_ROOT', returncode=0, stdout=stdout, stderr=''))
    return data


class HostMutationReceiver(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        # Every trial reads the same immutable Git revisions to validate its own receipt.
        cls.enterClassContext(patch.object(evidence.runtime, 'git_read', cache(evidence.runtime.git_read)))
        cls.contracts = evidence.load_contracts()
        archive = ROOT / 'docs/research/results/host-source-runtime/runtime.json.gz'
        cls.functional = json.loads(gzip.decompress(archive.read_bytes()))
        cls.receipt = transcript(cls.contracts, cls.functional)

    def validate(self, data):
        def git(*argv):
            if argv[:2] == ('rev-parse', '--verify') and argv[2] in (REVISION + '^{commit}', BUILD + '^{commit}'):
                return argv[2].removesuffix('^{commit}') + '\n'
            if argv == ('diff', BUILD, REVISION, '--', 'core'):
                return ''
            if argv[0] == 'rev-parse' and argv[1].startswith(REVISION + ':'):
                return self.receipt['source_objects'][argv[1].split(':', 1)[1]] + '\n'
            if argv[:2] == ('ls-tree', REVISION):
                return ''
            return evidence.runtime.git_read(*argv)
        with patch.object(evidence, 'git_read', side_effect=git):
            return evidence.validate_report(data)

    def test_complete_synthetic_coverage_is_not_new_qualification(self):
        result = self.validate(self.receipt)
        self.assertEqual(result, dict(original_core_admissions=14, admitted_abi_controls=4, admitted_semantic_mutants=10,
            nominal_refusals=2, reference_observations=14, native_observations=14, original_exports=10, mutant_exports=10, rust_builds=10, commands=149))
        self.assertEqual(len(self.receipt['commands']), 149)

    def test_scoped_mutations_change_one_line_and_keep_imports(self):
        originals = {r['id']: r for r in self.receipt['originals']}
        units = {u['id']: u for u in evidence.build_units(self.contracts)}
        for spec in evidence.build_mutants(self.contracts):
            original = originals[spec['unit']]
            changed, edit = evidence.mutate(original['core'], original['snapshot']['interface'], spec, units[spec['unit']])
            with self.subTest(spec=spec['id']):
                self.assertEqual(sum(a != b for a, b in zip(original['core'].splitlines(), changed.splitlines())), 1)
                self.assertEqual(changed.splitlines()[0], original['core'].splitlines()[0])
                self.assertEqual(changed.splitlines(keepends=True)[edit['line'] - 1], edit['replacement'])

    def test_duplicate_calls_labels_roots_or_changed_capture_fail_setup(self):
        spec = next(m for m in evidence.build_mutants(self.contracts) if m['category'] == 'semantic')
        original = next(r for r in self.receipt['originals'] if r['id'] == spec['unit'])
        unit = next(u for u in evidence.build_units(self.contracts) if u['id'] == spec['unit'])
        text = original['core']
        for kind, changed in (
                ('call', text.replace('  call first_desc7 v2 v3 -> b3 b4\n', '  call first_desc7 v2 v3 -> b3 b4\n' * 2)),
                ('label', text.replace('b4:\n', 'b4:\nb4:\n')),
                ('root', text + text),
                ('capture', text.replace('b4:\n  set v1 v3', 'b4:\n  set v1 0'))):
            with self.subTest(kind=kind), self.assertRaises(ValueError): evidence.mutate(changed, original['snapshot']['interface'], spec, unit)

    def test_actor_omissions_reordering_interruptions_and_wrong_argv_fail(self):
        for kind in ('missing', 'duplicate', 'reorder', 'interrupted', 'stderr', 'code', 'argv', 'cwd'):
            data = deepcopy(self.receipt); row = data['commands'][-1]
            if kind == 'missing': data['commands'].pop()
            elif kind == 'duplicate': data['commands'].append(deepcopy(row))
            elif kind == 'reorder': data['commands'][0], data['commands'][1] = data['commands'][1], data['commands'][0]
            elif kind == 'interrupted': row['outcome'] = 'KeyboardInterrupt'
            elif kind == 'stderr': row['stderr'] = None
            elif kind == 'code': row['returncode'] = False
            elif kind == 'argv': row['argv'][-1] = '$RUN_ROOT/unrelated.vive'
            else: row['cwd'] = '$RUN_ROOT'
            with self.subTest(kind=kind), self.assertRaises(ValueError): self.validate(data)

    def test_incomplete_functional_receipt_cannot_be_a_prerequisite(self):
        data = deepcopy(self.receipt); data['functional']['commands'].pop()
        with self.assertRaises(ValueError): self.validate(data)

    def test_admissions_alone_are_not_semantic_detections(self):
        data = deepcopy(self.receipt)
        semantic = [m['id'] for m in data['mutants'] if m['category'] == 'semantic']
        data['commands'] = [c for c in data['commands'] if not any(
            c['label'].startswith(identity + '-') and c['label'] not in (identity + '-admit', identity + '-snapshot')
            for identity in semantic)]
        with self.assertRaises(ValueError): self.validate(data)

    def test_environment_tool_or_original_rust_drift_stops_setup(self):
        for kind in ('environment', 'history', 'rust-version', 'target', 'original-rust'):
            data = deepcopy(self.receipt)
            if kind == 'environment': data['environment']['VIVE_LOOP_PROFILE'] = '/tmp/profile'
            elif kind == 'history': data['environment']['historical_VIVE_LOOP_PROFILE'] = None
            elif kind == 'rust-version': data['commands'][1]['stdout'] = 'rustc other\n'
            elif kind == 'target': data['tools']['target'] = 'other-target'
            else:
                original = next(r for r in data['originals'] if 'rust' in r); original['rust'] += '// drift\n'
                next(c for c in data['commands'] if c['label'] == original['id'] + '-original-export')['stdout'] = original['rust']
            with self.subTest(kind=kind), self.assertRaises(ValueError): self.validate(data)

    def test_core_tree_doc_exception_and_initializer_policy_are_exact(self):
        for kind in ('tree', 'guard', 'review', 'initializer'):
            data = deepcopy(self.receipt)
            if kind == 'tree': data['source_objects']['core'] = '0' * 40
            elif kind == 'guard': data['git_commands'][0]['argv'] = ['git', '--version']
            elif kind == 'review': data['contracts']['review']['core_document_deltas'].pop()
            else: data['initializers_after'][0]['present'] = True
            with self.subTest(kind=kind), self.assertRaises(ValueError): self.validate(data)

    def test_abi_and_nominal_controls_cannot_gain_runtime_artifacts(self):
        for category in ('abi', 'nominal'):
            data = deepcopy(self.receipt); row = next(r for r in data['mutants'] if r['category'] == category)
            row['rust'] = '// must not execute'
            with self.subTest(category=category), self.assertRaises(ValueError): self.validate(data)

    def test_changed_values_and_sibling_values_are_frozen_not_calibrated(self):
        for role in ('changed-witness', 'unchanged-success-sibling'):
            data = deepcopy(self.receipt); observation = next(r for r in data['observations'] if r['role'] == role)
            observation['actual']['words'] = [1, 99]; observation['expected']['words'] = [1, 99]
            next(c for c in data['commands'] if c['label'] == observation['mutant'] + '-' + observation['id'])['stdout'] = json.dumps(observation['actual'])
            with self.subTest(role=role), self.assertRaises(ValueError): self.validate(data)

    def test_reference_corruption_does_not_hide_in_matching_raw_and_summary(self):
        data = deepcopy(self.receipt); mutant = next(r for r in data['mutants'] if r['category'] == 'semantic')
        mutant['reference'][0]['ok'] = 1
        next(c for c in data['commands'] if c['label'] == mutant['id'] + '-reference')['stdout'] = json.dumps(mutant['reference'])
        with self.assertRaises(ValueError): self.validate(data)

    def test_mutation_scope_imports_provider_bytes_and_masks_are_bound(self):
        for kind in ('edit', 'core', 'import', 'provider', 'mask', 'tape', 'observer'):
            data = deepcopy(self.receipt); mutant = next(r for r in data['mutants'] if r['category'] == 'semantic')
            if kind == 'edit': mutant['edit']['continuation'] = 'other'
            elif kind == 'core': mutant['core'] += '# extra\n'
            elif kind == 'import': mutant['imports'][0]['target'] = '$VIVE_ROOT/other.vive'
            elif kind == 'provider': mutant['snapshot']['sources'][-1][1] += '# drift\n'
            elif kind == 'mask': evidence.root_procedure(mutant['snapshot']['interface'])['formals'][-1]['err'] = True
            elif kind == 'tape': mutant['reference_inputs'][0]['procedure'] = 'other'
            else: mutant['observer'] += '// drift\n'
            if kind in ('provider', 'mask'):
                next(c for c in data['commands'] if c['label'] == mutant['id'] + '-snapshot')['stdout'] = json.dumps(mutant['snapshot'])
            with self.subTest(kind=kind), self.assertRaises(ValueError): self.validate(data)

    def test_nominal_tool_crash_or_wrong_refusal_never_counts(self):
        for kind in ('crash', 'wrong'):
            data = deepcopy(self.receipt); mutant = next(r for r in data['mutants'] if r['category'] == 'nominal')
            row = next(c for c in data['commands'] if c['label'] == mutant['id'] + '-refuse')
            if kind == 'crash': row['returncode'] = -11
            else: row['stderr'] = mutant['diagnostic'] = 'unrelated parsing error'
            with self.subTest(kind=kind), self.assertRaises(ValueError): self.validate(data)

    def test_cleanup_missing_cases_and_wrong_counts_cannot_qualify(self):
        for kind in ('cleanup', 'consumer', 'counter', 'mutant', 'original', 'observation', 'artifacts'):
            data = deepcopy(self.receipt)
            if kind == 'cleanup': data['cleanup'].pop()
            elif kind == 'consumer': data['cleanup'][0]['active_consumers'] = [123]
            elif kind == 'counter': data['coverage']['native_observations'] = 13
            elif kind == 'mutant': data['mutants'].pop()
            elif kind == 'original': data['originals'].pop()
            elif kind == 'observation': data['observations'].pop()
            else: data['artifacts_verified'] = False
            with self.subTest(kind=kind), self.assertRaises(ValueError): self.validate(data)

    def test_incomplete_status_and_duplicate_json_fields_refuse(self):
        for status in ('running', 'failed'):
            data = deepcopy(self.receipt); data['status'] = status
            with self.subTest(status=status), self.assertRaises(ValueError): self.validate(data)
        with self.assertRaises(ValueError): evidence.decode('{"status":"failed","status":"passed"}')

    def test_startup_and_interruption_streams_survive_in_failed_reports(self):
        # An artificial process failure exercises orchestration only; no child runs.
        for exception in (OSError('synthetic startup failure'), KeyboardInterrupt('synthetic interrupt')):
            exception.stdout, exception.stderr = 'partial stdout\n', 'partial stderr\n'
            with self.subTest(exception=type(exception).__name__), tempfile.TemporaryDirectory() as temporary:
                root = Path(temporary).resolve(); output = root / '.local' / 'attempt'
                argv = ['run_source_mutations.py', '--functional-report', str(root / 'unused.json'), '--lake', '/synthetic/lake',
                        '--core-tools-built-from', BUILD, '--artifacts', str(output)]
                with patch.object(runner, 'ROOT', root), patch.object(runner.sys, 'argv', argv), \
                     patch.object(evidence, 'load_contracts', return_value=self.contracts), \
                     patch.object(runner, 'read_functional', return_value=(b'synthetic', self.functional)), \
                     patch.object(evidence, 'validate_functional', return_value=self.receipt['functional_validation']), \
                     patch.object(runner, 'run_process', side_effect=exception) as process, \
                     patch.dict(runner.os.environ, {}, clear=True), redirect_stderr(io.StringIO()):
                    if isinstance(exception, KeyboardInterrupt):
                        with self.assertRaises(KeyboardInterrupt): runner.main()
                    else:
                        self.assertEqual(runner.main(), 1)
                saved = json.loads((output / 'report.json').read_text())
                self.assertEqual(saved['status'], 'failed')
                self.assertEqual(saved['git_commands'][0]['outcome'], type(exception).__name__)
                self.assertEqual(saved['git_commands'][0]['stdout'], 'partial stdout\n')
                self.assertEqual(saved['git_commands'][0]['stderr'], 'partial stderr\n')
                self.assertEqual(saved['commands'], [])
                self.assertEqual(process.call_args.kwargs['env']['RUSTUP_AUTO_INSTALL'], '0')


if __name__ == '__main__':
    unittest.main()
