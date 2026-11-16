"""Synthetic target receipts and filesystem observers; no language qualification.

These tests invoke no Source/Core/Rust compiler or target command. Synthetic
passing actors only exercise the receipt validator and do not authenticate a
tool transcript. Temporary filesystem tests exercise capture behavior alone.
"""
from copy import deepcopy
from importlib import import_module
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

receiver = import_module('surface.tests.host-ordering.check_targets')
HERE = Path(__file__).resolve().parents[1] / 'host-ordering'
PLAN = json.loads((HERE / 'targets-plan.json').read_text())
SOURCE_PLAN = json.loads((HERE / 'source-plan.json').read_text())
REVISION, BUILD = '1' * 40, '2' * 40
OBJECTS = {path: format(i + 3, '040x') for i, path in enumerate(receiver.DEPENDENCIES)}


def provider_interface():
    nominals = [dict(name=row['name'], hostView=True, params=[], resource=False, hostOwned=False,
                    anchor=None, constructible=True,
                    fields=[dict(name=f['name'], ty=deepcopy(f['type'])) for f in row['fields']])
                for row in SOURCE_PLAN['host_schema']]
    return dict(nominals=nominals, procedures=[dict(name='ordering_host', params=[], keyParams=[], orderParams=[], formals=[
        dict(name='order', ty={'kind': 'host-record', 'name': 'Order'}, entry=True, ok=True, err=True, valueInput=True, loanFrom=None),
        dict(name='index', ty={'kind': 'host-record', 'name': 'Index'}, entry=True, ok=True, err=True, valueInput=True, loanFrom=None),
        dict(name='result', ty={'kind': 'word'}, entry=False, ok=True, err=True, loanFrom=None)])])


def transcript():
    """Author an explicitly artificial complete receipt without target execution."""
    provider = '$VIVE_ROOT/' + receiver.PROVIDER_PATH
    protected = [dict(path='.', resolved=provider, kind='regular-file', mode='0644',
                      hex=receiver.frozen_text(receiver.PROVIDER_PATH).encode('utf-8').hex())]
    snapshot = dict(version=1, entry=provider, sources=[[provider, receiver.frozen_text(receiver.PROVIDER_PATH)]],
                    interface=provider_interface())
    data = dict(status=receiver.PASSED, source_revision=REVISION, core_tools_built_from=BUILD,
                source_objects=deepcopy(OBJECTS), artifacts_relative='.local/synthetic-host-targets',
                source_runtime_execution=False, reference_execution=False, native_execution=False, backend_extension_execution=False,
                coverage=deepcopy(receiver.COUNTS), contracts=dict(plan=deepcopy(PLAN), source_plan=deepcopy(SOURCE_PLAN)),
                freezes=[dict(path=path, revision=freeze) for path, freeze in receiver.FREEZES.items()],
                tools=dict(python='/test/python', lake='/test/lake'), provider_state=protected,
                provider_before=deepcopy(snapshot), provider_after=deepcopy(snapshot), commands=[], cases=[], git_commands=[])

    def command(label, argv, stdout='', stderr='', code=0, case=None, cwd='$VIVE_ROOT'):
        protection = dict(provider=deepcopy(protected))
        if case is not None:
            protection.update(case_tree=receiver.expected_tree(case, PLAN), products=receiver.expected_products(case, PLAN))
        data['commands'].append(dict(label=label, argv=argv, cwd=cwd, returncode=code, stdout=stdout, stderr=stderr,
                                     protected_before=deepcopy(protection), protected_after=deepcopy(protection)))

    command('lean-version', ['/test/lake', 'env', 'lean', '--version'], 'Lean (version synthetic)\n', cwd='$VIVE_ROOT/core')
    command('provider-admit', ['$VIVE_ROOT/core/.lake/build/bin/vive', 'check', provider], 'checked synthetic\n')
    command('provider-snapshot-before', ['$VIVE_ROOT/core/.lake/build/bin/declarations', '--snapshot', provider], json.dumps(snapshot))
    for case in PLAN['cases']:
        base = '$RUN_ROOT/' + case['id']
        options = ['--core-library', provider, '--core-query', 'compiled', '--lake', '/test/lake']
        checked = dict(status='checked', profile='scalar-0-readonly-host', functions=1, core_admission='not-run')
        api = receiver.expected_api(SOURCE_PLAN)
        refusal = dict(status=case['expected']['status'], diagnostic=dict(code=case['expected']['diagnostic_code'], message='Synthetic expected refusal'))
        data['cases'].append(dict(id=case['id'], files=deepcopy(PLAN['source']['files']), check=deepcopy(checked), api=deepcopy(api), refusal=deepcopy(refusal)))
        command(case['id'] + '-check', ['/test/python', '$VIVE_ROOT/surface/vive', 'check', base + '/source.vive', *options], json.dumps(checked), case=case)
        command(case['id'] + '-api', ['/test/python', '$VIVE_ROOT/surface/vive', 'api', base + '/source.vive', '--entry', 'run', *options], json.dumps(api), case=case)
        command(case['id'] + '-refuse', receiver.target_argv(case, data['tools']), stderr=json.dumps(refusal), code=2, case=case)
    command('provider-snapshot-after', ['$VIVE_ROOT/core/.lake/build/bin/declarations', '--snapshot', provider], json.dumps(snapshot))
    for i, (argv, stdout) in enumerate(receiver.git_obligations(data)):
        data['git_commands'].append(dict(label='git-' + str(i), argv=['git', *argv], cwd='$VIVE_ROOT', returncode=0, stdout=stdout, stderr=''))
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
    raise ValueError('unknown synthetic Git evidence')


class HostTargetReceiver(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        # Populate only immutable data caches before installing the synthetic
        # Git-object reader. No compiler, public target or refusal oracle runs.
        receiver.validate_plan(PLAN, SOURCE_PLAN)
        cls.receipt = transcript()

    def validate(self, data):
        with patch.object(receiver, 'git_read', side_effect=synthetic_git):
            return receiver.validate_report(data, PLAN, SOURCE_PLAN)

    def test_complete_synthetic_receipt_has_exact_scope_and_actor_coverage(self):
        self.assertEqual(self.validate(self.receipt), dict(cases=8, commands=28, provider_admissions=1, snapshots=2,
                         source_checks=8, source_apis=8, target_refusals=8, Source_runtime=False, native=False, backend_extension=False))
        self.assertEqual((len(self.receipt['commands']), len(self.receipt['git_commands'])), (28, 131))

    def test_filesystem_observer_preserves_modes_bytes_empty_directories_and_links(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary).resolve(); root.chmod(0o750)
            (root / 'empty').mkdir(); (root / 'empty').chmod(0o700)
            (root / 'data').write_bytes(b'\x00\xff\n'); (root / 'data').chmod(0o640)
            (root / 'link').symlink_to('data')
            rows = {row['path']: row for row in receiver.capture_tree(root)}
            self.assertEqual(rows['.']['mode'], '0750')
            self.assertEqual(rows['data']['hex'], '00ff0a')
            self.assertEqual(rows['data']['mode'], '0640')
            self.assertEqual(rows['empty']['kind'], 'directory')
            self.assertEqual(rows['empty']['mode'], '0700')
            self.assertEqual(rows['link']['kind'], 'symlink')
            self.assertEqual(rows['link']['target'], 'data')
            self.assertEqual(rows['link']['resolved'], str(root / 'data'))
            self.assertFalse(any(row['path'].startswith('link/') for row in rows.values()))
            self.assertEqual(receiver.capture_tree(root / 'absent'), [dict(path='.', resolved=str(root / 'absent'), kind='absent')])

    def test_missing_duplicate_extra_or_reordered_actors_cannot_qualify(self):
        for kind in ('missing', 'duplicate', 'extra', 'reordered'):
            data = deepcopy(self.receipt)
            if kind == 'missing': data['commands'].pop()
            elif kind == 'duplicate': data['commands'].append(deepcopy(data['commands'][-1]))
            elif kind == 'extra': data['commands'].append(dict(data['commands'][-1], label='other-actor'))
            else: data['commands'][0], data['commands'][1] = data['commands'][1], data['commands'][0]
            with self.subTest(kind=kind), self.assertRaises(ValueError): self.validate(data)

    def test_wrong_exit_lost_streams_interruptions_argv_and_cwd_refuse(self):
        for kind in ('tool-error', 'success', 'boolean-code', 'interrupt', 'stdout', 'stderr', 'argv', 'cwd'):
            data = deepcopy(self.receipt)
            row = next(c for c in data['commands'] if c['label'] == 'run-absent-refuse')
            if kind == 'tool-error': row['returncode'] = 3
            elif kind == 'success': row['returncode'] = 0
            elif kind == 'boolean-code': row['returncode'] = False
            elif kind == 'interrupt': row['outcome'] = 'TimeoutExpired'
            elif kind == 'stdout': row['stdout'] = None
            elif kind == 'stderr': row['stderr'] = None
            elif kind == 'argv': row['argv'][-1] = '/test/unrelated-lake'
            else: row['cwd'] = '$RUN_ROOT'
            with self.subTest(kind=kind), self.assertRaises(ValueError): self.validate(data)

    def test_matching_wrong_refusal_raw_and_summary_cannot_replace_frozen_precedence(self):
        for identity, code in (('grouped-existing', 'S_LIBRARY'), ('grouped-absent', 'S_EXPORT_GROUP'), ('run-existing', 'S_UNSUPPORTED')):
            data = deepcopy(self.receipt); case = next(c for c in data['cases'] if c['id'] == identity)
            case['refusal']['diagnostic']['code'] = code
            next(c for c in data['commands'] if c['label'] == identity + '-refuse')['stderr'] = json.dumps(case['refusal'])
            with self.subTest(identity=identity), self.assertRaises(ValueError): self.validate(data)

    def test_no_case_or_diagnostic_detail_may_be_omitted(self):
        for kind in ('missing', 'duplicate', 'message'):
            data = deepcopy(self.receipt)
            if kind == 'missing': data['cases'].pop()
            elif kind == 'duplicate': data['cases'].append(deepcopy(data['cases'][0]))
            else:
                data['cases'][0]['refusal']['diagnostic']['message'] = ''
                next(c for c in data['commands'] if c['label'] == data['cases'][0]['id'] + '-refuse')['stderr'] = json.dumps(data['cases'][0]['refusal'])
            with self.subTest(kind=kind), self.assertRaises(ValueError): self.validate(data)

    def test_correlated_wrong_source_API_schema_or_fingerprint_is_rejected(self):
        for kind in ('schema', 'fingerprint', 'profile'):
            data = deepcopy(self.receipt); case = data['cases'][0]
            if kind == 'schema': case['api']['hosts'][0]['fields'] = []
            elif kind == 'fingerprint': case['api']['fingerprint'] = '0' * 64
            else: case['check']['profile'] = 'scalar-0'
            operation = 'check' if kind == 'profile' else 'api'
            next(c for c in data['commands'] if c['label'] == case['id'] + '-' + operation)['stdout'] = json.dumps(case[operation])
            with self.subTest(kind=kind), self.assertRaises(ValueError): self.validate(data)

    def test_changed_output_source_modes_kinds_or_extra_residue_cannot_hide_in_equal_snapshots(self):
        for kind in ('product', 'source', 'mode', 'kind', 'residue', 'empty-directory'):
            data = deepcopy(self.receipt)
            row = next(c for c in data['commands'] if c['label'] == 'grouped-existing-refuse')
            for phase in ('protected_before', 'protected_after'):
                tree = row[phase]['case_tree']
                if kind == 'product': next(x for x in tree if x['path'] == 'products/keep.txt')['hex'] = '00'
                elif kind == 'source': next(x for x in tree if x['path'] == 'source.vive')['hex'] = '00'
                elif kind == 'mode': next(x for x in tree if x['path'] == 'products/keep.txt')['mode'] = '0600'
                elif kind == 'kind': next(x for x in tree if x['path'] == 'products')['kind'] = 'symlink'
                elif kind == 'empty-directory': tree[:] = [x for x in tree if x['path'] != 'products/empty']
                else: tree.append(dict(path='.manifest.pending', kind='regular-file', mode='0640', hex='00', resolved='$RUN_ROOT/grouped-existing/.manifest.pending'))
            with self.subTest(kind=kind), self.assertRaises(ValueError): self.validate(data)

    def test_new_absent_products_or_actual_one_sided_mutation_are_rejected(self):
        for kind in ('new-product', 'one-sided-source'):
            data = deepcopy(self.receipt); row = next(c for c in data['commands'] if c['label'] == 'run-absent-refuse')
            state = row['protected_after']
            if kind == 'new-product':
                state['products']['product.keep'] = [dict(path='.', kind='regular-file', mode='0640', hex='00', resolved='$RUN_ROOT/run-absent/product.keep')]
            else: next(x for x in state['case_tree'] if x['path'] == 'source.vive')['mode'] = '0600'
            with self.subTest(kind=kind), self.assertRaises(ValueError): self.validate(data)

    def test_provider_source_text_cannot_hide_in_matching_snapshot_raw_and_summary(self):
        data = deepcopy(self.receipt)
        for phase in ('before', 'after'):
            data['provider_' + phase]['sources'][0][1] += '\n# changed\n'
            next(c for c in data['commands'] if c['label'] == 'provider-snapshot-' + phase)['stdout'] = json.dumps(data['provider_' + phase])
        with self.assertRaises(ValueError): self.validate(data)

    def test_provider_markers_masks_or_initial_protection_cannot_be_forged(self):
        for kind in ('marker', 'mask', 'protection'):
            data = deepcopy(self.receipt)
            if kind == 'protection':
                data['provider_state'][0]['hex'] = '00'
                for row in data['commands']:
                    row['protected_before']['provider'] = deepcopy(data['provider_state'])
                    row['protected_after']['provider'] = deepcopy(data['provider_state'])
            else:
                for phase in ('before', 'after'):
                    interface = data['provider_' + phase]['interface']
                    if kind == 'marker': interface['nominals'][0]['hostView'] = 1
                    else: interface['procedures'][0]['formals'][0]['valueInput'] = False
                    next(c for c in data['commands'] if c['label'] == 'provider-snapshot-' + phase)['stdout'] = json.dumps(data['provider_' + phase])
            with self.subTest(kind=kind), self.assertRaises(ValueError): self.validate(data)

    def test_changed_source_files_contracts_freezes_or_backend_scope_refuse(self):
        for kind in ('source', 'contract', 'freeze', 'backend', 'runtime', 'counter'):
            data = deepcopy(self.receipt)
            if kind == 'source': data['cases'][0]['files']['source.vive'] += '// changed\n'
            elif kind == 'contract': data['contracts']['plan']['cases'][0]['expected']['diagnostic_code'] = 'S_TYPE'
            elif kind == 'freeze': data['freezes'][0]['revision'] = '0' * 40
            elif kind == 'backend': data['backend_extension_execution'] = True
            elif kind == 'runtime': data['source_runtime_execution'] = True
            else: data['coverage']['rust_builds'] = 1
            with self.subTest(kind=kind), self.assertRaises(ValueError): self.validate(data)

    def test_git_guards_tool_pin_source_objects_and_leaf_dependencies_are_exact(self):
        for kind in ('missing', 'version', 'diff', 'scope', 'pin', 'revision', 'object'):
            data = deepcopy(self.receipt)
            if kind == 'missing': data['git_commands'].pop()
            elif kind == 'version': data['git_commands'][0]['argv'] = ['git', '--version']
            elif kind == 'diff': data['git_commands'][4]['argv'][-1] = 'surface/compiler'
            elif kind == 'scope': data['git_commands'][3]['argv'][-1] = 'surface/tests/host-ordering'
            elif kind == 'pin': data['core_tools_built_from'] = '3' * 40
            elif kind == 'revision': data['source_revision'] = 'HEAD'
            else: data['source_objects']['surface/compiler'] = '0' * 40
            with self.subTest(kind=kind), self.assertRaises(ValueError): self.validate(data)

    def test_incomplete_status_and_duplicate_json_fields_fail_under_optimized_python(self):
        for status in ('running', 'failed'):
            data = deepcopy(self.receipt); data['status'] = status
            with self.subTest(status=status), self.assertRaises(ValueError): self.validate(data)
        with self.assertRaises(ValueError): receiver.decode('{"status":"failed","status":"passed"}')


if __name__ == '__main__':
    unittest.main()
