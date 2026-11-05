"""Synthetic Main36 receipt corruption tests; no language/runtime execution."""
from copy import deepcopy
from importlib import import_module
import json
import posixpath
import unittest
from unittest.mock import patch

e = import_module('surface.tests.host-ordering.algorithm.ablation.main_evidence')
FROZEN = e.contracts()
REVISION, BUILD = '1' * 40, '2' * 40
OBJECTS = {p: format(i + 3, '040x') for i, p in enumerate(e.DEPENDENCIES)}
TOOLS = dict(python='/synthetic/python', lake='/synthetic/lake', rustc='/synthetic/rustc', target='x86_64-unknown-linux-gnu')


def interface(item=None):
    result = dict(nominals=[dict(name=row['name'], params=[], resource=False, hostOwned=False,
        anchor=None, constructible=True, hostView=True,
        fields=[dict(name=f['name'], ty=deepcopy(f['type'])) for f in row['fields']])
        for row in FROZEN['source_plan']['host_schema']], procedures=[dict(name='ordering_host')])
    for name, inputs in e.base.SIGNATURES.items():
        fs = [dict(name=n, ty={'kind': 'word'} if ty == 'word' else {'kind': 'host-record', 'name': ty},
            entry=True, ok=True, err=True, valueInput=True, loanFrom=None) for n, ty in inputs]
        fs.append(dict(name='result', ty={'kind': 'word'}, entry=False, ok=True, err=False, loanFrom=None))
        result['procedures'].append(dict(name=name, params=[], keyParams=[], orderParams=[], formals=fs))
    if item:
        fs = [dict(name=n, ty={'kind': 'host-record', 'name': ty}, entry=True, ok=True, err=True, valueInput=True)
              for n, ty in [('order', 'Order'), ('index', 'Index')]]
        fs += [dict(name=n, ty={'kind': 'word'}, entry=False, ok=True, err=False) for n in ('tag', 'payload')]
        result['procedures'].append(dict(name='surface_export', params=[], keyParams=[], orderParams=[], formals=fs))
    return result


def transcript():
    """Success-shaped artificial bookkeeping, explicitly never qualification."""
    data = dict(status=e.PASSED, source_revision=REVISION, core_tools_built_from=BUILD,
        source_objects=deepcopy(OBJECTS), artifacts_relative='.local/synthetic-ablation-main',
        contracts=FROZEN, coverage=deepcopy(e.COUNTS), separate_cohorts=deepcopy(e.SEPARATE),
        source_execution=True, reference_execution=True, native_execution=True, artifacts_verified=True,
        environment=dict(VIVE_LOOP_PROFILE=None, RUSTUP_AUTO_INSTALL='0'), tools=deepcopy(TOOLS),
        initializers_before=[dict(path=p, present=False) for p in e.INITIALIZERS],
        initializers_after=[dict(path=p, present=False) for p in e.INITIALIZERS],
        freezes=[dict(path=p, revision=r) for p, r in e.FREEZES.items()], source_files=e.source_files(FROZEN),
        protection=e.protection(FROZEN), protection_after=e.protection(FROZEN), commands=[], artifacts=[],
        git_commands=[], cleanup=[], recovered_bytes=0, recovered_allocated_bytes=0, remaining_outputs=[])
    artifacts = {}
    for spec in e.obligations(data, FROZEN):
        kind, item, answer, text = spec['kind'], spec.get('unit'), None, ''
        if kind == 'lean': text = 'Lean (version synthetic)\n'
        elif kind == 'rust-version': text = 'rustc synthetic\nhost: ' + TOOLS['target'] + '\n'
        elif kind == 'rust-cfg': text = 'target_pointer_width="64"\ntarget_os="linux"\n'
        elif kind == 'admit': text = 'checked synthetic\n'
        elif kind == 'provider': answer = dict(version=1, entry='$VIVE_ROOT/' + e.c.PROVIDER,
            sources=[['$VIVE_ROOT/' + r['path'], r['text']] for r in e.c.provider_sources()], interface=interface())
        elif kind == 'check': answer = dict(status='checked', profile='scalar-0-readonly-host',
            functions=13 if spec['arm'] in ('A2', 'A3') else 7, core_admission='not-run')
        elif kind in ('full-api', 'selected-api'): answer = e.expected_api(spec['arm'], kind == 'selected-api')
        elif kind == 'context': answer = e.expected_context(spec['arm'], FROZEN)
        else:
            if kind == 'emit':
                relative = posixpath.relpath(e.c.PROVIDER, data['artifacts_relative'] + '/' + item['id'])
                core = ('import ' + relative + '\nproc surface_export in val order:Order val index:Index tag?:word payload?:word '
                        'ok = tag payload err =\n  set tag 1\n  set payload 0\n  return ok\nend\n')
                artifact = dict(id=item['id'], core=core, map=dict(source='source.vive', mappings=[dict(core_line=3, line=1, column=1)]))
                artifacts[item['id']] = artifact; data['artifacts'].append(artifact)
            else: artifact = artifacts[item['id']]
            if kind == 'snapshot':
                entry = '$RUN_ROOT/' + item['id'] + '/generated.vive'
                answer = dict(version=1, entry=entry, sources=[[entry, artifact['core']],
                    *[['$VIVE_ROOT/' + r['path'], r['text']] for r in e.c.provider_sources()]], interface=interface(item))
                artifact['snapshot'] = answer
            elif kind == 'reference':
                answer = e.base.reference_expected(FROZEN['behavior'])
                artifact.update(inputs=e.reference_inputs(item), reference=answer)
            elif kind == 'export':
                text = '// Synthetic Rust, not compiled.\n'
                artifact.update(rust=text, observer=e.render_observer(item))
                values = {'generated.vive': artifact['core'], 'generated.rs': text, 'observer.rs': artifact['observer'],
                    'source-map.json': json.dumps(artifact['map']) + '\n', 'inputs.json': json.dumps(artifact['inputs']) + '\n'}
                artifact['files'] = {name: dict(kind='regular-file', canonical='$RUN_ROOT/' + item['id'] + '/' + name,
                                               mode='0644', text=value) for name, value in values.items()}
            elif kind == 'native': answer = e.base.native_expected(spec['row'])
        if answer is not None: text = json.dumps(answer)
        data['commands'].append(dict(label=spec['label'], argv=spec['argv'], cwd=spec['cwd'], returncode=0,
            stdout=text, stderr='', protected_before=data['protection'], protected_after=data['protection']))
        if spec.get('retire_after'):
            data['cleanup'].append(dict(path=spec['argv'][0], after_label=spec['label'], completed_commands=len(data['commands']),
                removed=True, absent_after=True, active_consumers=[], recovered_bytes=0, recovered_allocated_bytes=0))
    for index, (argv, stdout) in enumerate(e.git_obligations(data)):
        data['git_commands'].append(dict(label='git-' + str(index), argv=['git', *argv], cwd='$VIVE_ROOT', returncode=0, stdout=stdout, stderr=''))
    return data


def synthetic_git(*argv):
    if argv[:2] == ('rev-parse', '--verify'):
        revision = argv[2].removesuffix('^{commit}')
        if revision in (REVISION, BUILD): return revision + '\n'
    if argv == ('diff', BUILD, REVISION, '--', 'core'): return ''
    if argv[0] == 'rev-parse' and argv[1].startswith(REVISION + ':'):
        return OBJECTS[argv[1].split(':', 1)[1]] + '\n'
    raise ValueError('unexpected synthetic Git read: ' + repr(argv))


class AblationMainReceiver(unittest.TestCase):
    @classmethod
    def setUpClass(cls): cls.receipt = transcript()

    def validate(self, data):
        with patch.object(e.rt, 'git_read', side_effect=synthetic_git): return e.validate_report(data, FROZEN)

    def change_stdout(self, data, label, change):
        row = next(r for r in data['commands'] if r['label'] == label)
        value = json.loads(row['stdout']); change(value); row['stdout'] = json.dumps(value)
        return value

    def test_complete_synthetic_transcript_has_frozen_counts_only(self):
        answer = self.validate(self.receipt)
        self.assertEqual((answer['commands'], answer['Reference'], answer['native'], answer['builds']), (979, 432, 864, 24))
        self.assertEqual(len(e.units(FROZEN)), 12)
        self.assertEqual(len(self.receipt['cleanup']), 24)

    def test_templates_retain_scopes_and_order(self):
        specs = e.obligations(self.receipt, FROZEN)
        self.assertEqual([s['label'] for s in specs[:5]], ['lean-version', 'rustc-version', 'rustc-target-cfg', 'provider-admit-before', 'provider-before'])
        self.assertEqual(sum(s['kind'] == 'native' for s in specs), 864)
        self.assertEqual(sum(s.get('retire_after', False) for s in specs), 24)
        self.assertEqual(e.expected_context('A2', FROZEN)['omitted_functions'], 6)
        self.assertEqual(e.expected_context('A0M', FROZEN)['functions']['run']['source'], 'source.vive')
        self.assertNotEqual(e.expected_api('A0', False), e.expected_api('A0', True))
        self.assertEqual(e.expected_api('A2', False), e.expected_api('A2', True))

    def test_missing_duplicate_or_reordered_actor_fails(self):
        for kind in ('missing', 'duplicate', 'reorder', 'failure', 'stream', 'argv', 'cwd'):
            data = deepcopy(self.receipt)
            if kind == 'missing': data['commands'].pop()
            elif kind == 'duplicate': data['commands'].append(deepcopy(data['commands'][0]))
            elif kind == 'reorder': data['commands'][0:2] = reversed(data['commands'][0:2])
            elif kind == 'failure': data['commands'][-1].update(returncode=1, outcome='TimeoutExpired')
            elif kind == 'stream': data['commands'][0]['stdout'] = None
            elif kind == 'argv': data['commands'][-1]['argv'][-1] = '$RUN_ROOT/wrong.vive'
            else: data['commands'][-1]['cwd'] = '$RUN_ROOT'
            with self.subTest(kind=kind), self.assertRaises(ValueError): self.validate(data)

    def test_correlated_wrong_answers_never_replace_literals(self):
        data = deepcopy(self.receipt)
        value = self.change_stdout(data, 'A0-inline-reference', lambda rows: rows[0].update(words=[0, 0]))
        data['artifacts'][0]['reference'] = value
        with self.assertRaises(ValueError): self.validate(data)
        data = deepcopy(self.receipt)
        self.change_stdout(data, 'A3-shared-O3-empty-both', lambda row: row.update(words=[0, 0]))
        with self.assertRaises(ValueError): self.validate(data)

    def test_api_migration_and_context_closure_fail_closed(self):
        for label, mutation in (
            ('A0-full-api', lambda row: row['domains'].pop('Count')),
            ('A2-selected-api', lambda row: row.update(**e.expected_api('A0'))),
            ('A1M-context', lambda row: row.update(revision=e.expected_context('A1', FROZEN)['revision'])),
            ('A3-context', lambda row: row['functions']['run'].update(calls=['ordering_host'])),
            ('A2-context', lambda row: row['functions']['host_accessor_wrappers.read_order_count'].update(source='source.vive'))):
            data = deepcopy(self.receipt); self.change_stdout(data, label, mutation)
            with self.subTest(label=label), self.assertRaises(ValueError): self.validate(data)

    def test_strict_booleans_numeric_words_and_decode(self):
        for mutation in (lambda row: row.update(ok=1), lambda row: row.update(words=[True, 0]),
                         lambda row: row['allocations'].update(alloc=False)):
            data = deepcopy(self.receipt); self.change_stdout(data, 'A0-inline-O0-empty-both', mutation)
            with self.assertRaises(ValueError): self.validate(data)
        for text in ('{"x":1,"x":2}', '{"x":NaN}', '{"x":1e999}'):
            with self.subTest(text=text), self.assertRaises(ValueError): e.decode(text)

    def test_custody_masks_schema_and_provider_closure_fail(self):
        for mutation in (
            lambda s: s['interface']['procedures'][-1]['formals'][2].update(err=True),
            lambda s: s['interface']['procedures'][-1]['formals'][0].update(valueInput=False),
            lambda s: s['interface']['nominals'][0].update(hostView=False),
            lambda s: s['sources'][-1].__setitem__(1, 'changed host')):
            data = deepcopy(self.receipt)
            answer = self.change_stdout(data, 'A0-inline-snapshot', mutation)
            data['artifacts'][0]['snapshot'] = answer
            with self.assertRaises(ValueError): self.validate(data)

    def test_import_retarget_and_hidden_policy_delegate_fail(self):
        for extra in ('import wrong.vive\n', '  call ordering_host order index result -> a b\n'):
            data = deepcopy(self.receipt); artifact = data['artifacts'][0]; artifact['core'] += extra
            artifact['files']['generated.vive']['text'] = artifact['core']
            answer = self.change_stdout(data, 'A0-inline-snapshot', lambda s: s['sources'][0].__setitem__(1, artifact['core']))
            artifact['snapshot'] = answer
            with self.assertRaises(ValueError): self.validate(data)

    def test_artifact_source_and_guard_inventory_fail(self):
        for kind in ('unit', 'source', 'mode', 'text', 'map', 'guard', 'object', 'final'):
            data = deepcopy(self.receipt)
            if kind == 'unit': data['artifacts'].pop()
            elif kind == 'source': data['source_files'][2]['files'].pop()
            elif kind == 'mode': data['artifacts'][0]['files']['observer.rs']['mode'] = '0755'
            elif kind == 'text': data['artifacts'][0]['files']['observer.rs']['text'] += '\n'
            elif kind == 'map': data['artifacts'][0]['map']['mappings'][0]['source'] = 'missing.vive'
            elif kind == 'guard': data['git_commands'].pop()
            elif kind == 'object': data['source_objects']['core'] = 'f' * 40
            else: data['protection_after'] = {}
            with self.subTest(kind=kind), self.assertRaises(ValueError): self.validate(data)

    def test_delayed_or_incomplete_cleanup_fails(self):
        for kind in ('late', 'active', 'missing', 'remaining', 'bytes'):
            data = deepcopy(self.receipt)
            if kind == 'late': data['cleanup'][0]['completed_commands'] += 1
            elif kind == 'active': data['cleanup'][0]['active_consumers'] = [12345]
            elif kind == 'missing': data['cleanup'].pop()
            elif kind == 'remaining': data['remaining_outputs'] = [data['cleanup'][0]['path']]
            else: data['recovered_allocated_bytes'] = True
            with self.subTest(kind=kind), self.assertRaises(ValueError): self.validate(data)

    def test_failed_or_overstated_checkpoint_cannot_pass(self):
        for key, value in (('status', 'running'), ('source_execution', 1), ('coverage', {}),
                           ('separate_cohorts', {'controlled_policy13': 'passed'})):
            data = deepcopy(self.receipt); data[key] = value
            with self.subTest(key=key), self.assertRaises(ValueError): self.validate(data)


if __name__ == '__main__': unittest.main()
