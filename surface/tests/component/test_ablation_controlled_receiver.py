"""Synthetic controlled receipts and fake launch failure; no qualification."""
from copy import deepcopy
from importlib import import_module
import json
import posixpath
import unittest
from unittest.mock import patch

e = import_module('surface.tests.host-ordering.algorithm.ablation.controlled_evidence')
mh = import_module('surface.tests.component.test_ablation_main_receiver')
FROZEN = e.contracts()
for _path in e.old.FREEZES: e.old.frozen(_path)
REVISION, BUILD = '3' * 40, '4' * 40
OBJECTS = {**mh.OBJECTS, **{p: format(i + 1000, '040x') for i, p in enumerate(e.DEPENDENCIES) if p not in mh.OBJECTS}}


def synthetic_git(*argv):
    if argv[:2] == ('rev-parse', '--verify') and argv[2].removesuffix('^{commit}') in (REVISION, BUILD):
        return argv[2].removesuffix('^{commit}') + '\n'
    if argv == ('diff', BUILD, REVISION, '--', 'core'): return ''
    if argv[0] == 'rev-parse' and argv[1].startswith(REVISION + ':'): return OBJECTS[argv[1].split(':', 1)[1]] + '\n'
    return mh.synthetic_git(*argv)


def transcript(prior):
    data = dict(status=e.PASSED, source_revision=REVISION, core_tools_built_from=BUILD, source_objects=deepcopy(OBJECTS),
        contracts=FROZEN, artifacts_relative='.local/synthetic-ablation-controlled', coverage=deepcopy(e.COUNTS),
        separate_cohorts=deepcopy(e.SEPARATE), environment=dict(VIVE_LOOP_PROFILE=None, RUSTUP_AUTO_INSTALL='0'),
        tools=deepcopy(mh.TOOLS), source_execution=True, reference_execution=True, native_execution=True, artifacts_verified=True,
        initializers_before=[dict(path=p, present=False) for p in e.INITIALIZERS],
        initializers_after=[dict(path=p, present=False) for p in e.INITIALIZERS],
        freezes=[dict(path=p, revision=r) for p, r in e.FREEZES.items()], source_files=e.source_files(FROZEN),
        commands=[], git_commands=[], artifacts=[], cleanup=[], remaining_outputs=[], recovered_bytes=0, recovered_allocated_bytes=0)
    data['fixtures'] = e.fixtures(FROZEN, data['artifacts_relative'])
    data['protection'] = e.protection(FROZEN, data['artifacts_relative']); data['protection_after'] = data['protection']
    with patch.object(e.rt, 'git_read', side_effect=synthetic_git): data['main_prerequisite'] = e.prerequisite(prior, data, FROZEN)
    providers = {f['id']: f for f in data['fixtures']}; artifacts = {}
    for spec in e.obligations(data, FROZEN):
        kind, item, answer, text = spec['kind'], spec.get('unit'), None, ''
        if kind in ('lean', 'rust-version', 'rust-cfg'):
            text = next(r['stdout'] for r in prior['commands'] if r['label'] == spec['label'])
        elif kind == 'admit': text = 'checked synthetic\n'
        elif kind == 'provider':
            f = providers[spec['history']]
            answer = dict(version=1, entry=f['path'], sources=[[f['path'], f['text']],
                ['$VIVE_ROOT/' + e.c.HOST, e.c.frozen_text(e.c.HOST)]], interface=mh.interface())
        elif kind == 'check':
            arm = spec['arm']; answer = dict(status='checked', profile='scalar-0-readonly-host', core_admission='not-run',
                functions=12 if arm == 'common' else 13 if arm in ('A2', 'A3') else 7)
        elif kind in ('full-api', 'selected-api'): answer = e.expected_api(spec['arm'], FROZEN, kind == 'selected-api')
        elif kind == 'context': answer = e.expected_context(spec['arm'], FROZEN)
        else:
            fixture = providers[item['history']]
            if kind == 'emit':
                target = data['artifacts_relative'] + '/' + item['history'] + '/provider.vive'
                relative = posixpath.relpath(target, data['artifacts_relative'] + '/' + item['id'])
                inputs = 'val order:Order' + (' val index:Index' if item['cohort'] == 'algorithm' else '')
                core = 'import ' + relative + '\nproc surface_export in ' + inputs + ' tag?:word payload?:word ok = tag payload err =\n  set tag 1\n  set payload 0\n  return ok\nend\n'
                artifact = dict(id=item['id'], core=core, map=dict(source='source.vive', mappings=[dict(core_line=3, line=1, column=1)]))
                artifacts[item['id']] = artifact; data['artifacts'].append(artifact)
            else: artifact = artifacts[item['id']]
            if kind == 'snapshot':
                entry = '$RUN_ROOT/' + item['id'] + '/generated.vive'; interface = mh.interface(item)
                if item['cohort'] == 'count_wrapper': interface['procedures'][-1]['formals'].pop(1)
                answer = dict(version=1, entry=entry, sources=[[entry, artifact['core']], [fixture['path'], fixture['text']],
                    ['$VIVE_ROOT/' + e.c.HOST, e.c.frozen_text(e.c.HOST)]], interface=interface)
                artifact['snapshot'] = answer
            elif kind == 'reference':
                answer = e.old.reference_expected(item, FROZEN['controlled'])
                artifact.update(inputs=e.reference_inputs(item), reference=answer)
            elif kind == 'export':
                text = '// Synthetic Rust, not compiled.\n'; artifact.update(rust=text, observer=e.render_observer(item))
                values = {'generated.vive': artifact['core'], 'generated.rs': text, 'observer.rs': artifact['observer'],
                    'source-map.json': json.dumps(artifact['map']) + '\n', 'inputs.json': json.dumps(artifact['inputs']) + '\n'}
                artifact['files'] = {n: dict(kind='regular-file', canonical='$RUN_ROOT/' + item['id'] + '/' + n,
                    mode='0644', text=v) for n, v in values.items()}
            elif kind == 'native': answer = e.old.native_expected(item['rows'][0], FROZEN['controlled'])
        if answer is not None: text = json.dumps(answer)
        data['commands'].append(dict(label=spec['label'], argv=spec['argv'], cwd=spec['cwd'], returncode=0, stdout=text, stderr='',
            protected_before=data['protection'], protected_after=data['protection']))
        if spec.get('retire_after'):
            data['cleanup'].append(dict(path=spec['argv'][0], after_label=spec['label'], completed_commands=len(data['commands']),
                removed=True, absent_after=True, active_consumers=[], recovered_bytes=0, recovered_allocated_bytes=0))
    for i, (argv, stdout) in enumerate(e.git_obligations(data)):
        data['git_commands'].append(dict(label='git-' + str(i), argv=['git', *argv], cwd='$VIVE_ROOT', returncode=0, stdout=stdout, stderr=''))
    return data


class AblationControlledReceiver(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.prior = mh.transcript(); cls.receipt = transcript(cls.prior)

    def validate(self, data, prior=None):
        with patch.object(e.rt, 'git_read', side_effect=synthetic_git):
            return e.validate_report(data, FROZEN, self.prior if prior is None else prior)

    def actor(self, label):
        return next(s for s in e.obligations(self.receipt, FROZEN) if s['label'] == label)

    def test_complete_synthetic_receipt_has_only_planned_scope(self):
        self.assertEqual(self.validate(self.receipt)['commands'], 1797)
        items = e.units(FROZEN)
        self.assertEqual((len(items), sum(u['arm'] == 'common' for u in items)), (158, 2))
        self.assertEqual([g['id'] for g in e.groups(FROZEN)][-1], 'count-upper-bound')
        self.assertEqual(sum(s['kind'] == 'build' for s in e.obligations(self.receipt, FROZEN)), 316)

    def test_prerequisite_missing_raw_commands_does_not_qualify(self):
        prior = deepcopy(self.prior); prior['commands'].pop()
        with self.assertRaises(ValueError): self.validate(self.receipt, prior)

    def test_changed_shared_dependency_refuses_even_with_valid_current_object(self):
        data = deepcopy(self.receipt); data['source_objects']['surface/compiler'] = 'a' * 40
        with patch.dict(OBJECTS, {'surface/compiler': 'a' * 40}), self.assertRaises(ValueError): self.validate(data)

    def test_fresh_tool_identity_difference_stops_before_provider(self):
        spec = self.actor('rustc-version'); row = deepcopy(self.receipt['commands'][1]); row['stdout'] += 'changed\n'
        with self.assertRaises(ValueError): e.validate_actor(spec, row, None, self.receipt, FROZEN, self.prior)

    def test_exact_one_body_and_preserved_import_are_required(self):
        for kind in ('body', 'header', 'import', 'missing'):
            data = deepcopy(self.receipt)
            if kind == 'missing': data['fixtures'].pop()
            else:
                old = {'body': '  set result 4294967296', 'header': 'result?:word', 'import': 'import '}[kind]
                data['fixtures'][0]['text'] = data['fixtures'][0]['text'].replace(old, old + ' wrong', 1)
            with self.subTest(kind=kind), self.assertRaises(ValueError): self.validate(data)

    def test_error_trap_and_common_max_are_independent_literals(self):
        labels = ['count-overflow-A0-inline-O0-count-overflow',
            'ordinary-error-host_order_count-A3-shared-O3-ordinary-error-host_order_count',
            'count-upper-bound-common-inline-O0-count-upper-bound']
        for label in labels:
            spec = self.actor(label); row = deepcopy(next(r for r in self.receipt['commands'] if r['label'] == label))
            value = json.loads(row['stdout']); value.update(ok=True, words=[1, 0]); row['stdout'] = json.dumps(value)
            artifact = next(a for a in self.receipt['artifacts'] if a['id'] == spec['unit']['id'])
            with self.subTest(label=label), self.assertRaises(ValueError): e.validate_actor(spec, row, artifact, self.receipt, FROZEN, self.prior)

    def test_common_wrapper_has_only_order_and_full_api_is_separate(self):
        value = e.expected_api('common', FROZEN)
        self.assertEqual(list(value['functions']), ['read_order_count'])
        self.assertEqual([h['name'] for h in value['hosts']], ['Order', 'Condition'])
        self.assertEqual(len(e.expected_api('common', FROZEN, False)['functions']), 6)
        item = next(u for u in e.units(FROZEN) if u['arm'] == 'common')
        self.assertEqual(item['input_records'], ['Order'])
        self.assertEqual(len(e.reference_inputs(item)[0]['inputs']), 1)

    def test_actor_guard_artifact_or_cleanup_omission_fails(self):
        for key in ('commands', 'git_commands', 'artifacts', 'cleanup'):
            data = deepcopy(self.receipt); data[key].pop()
            with self.subTest(key=key), self.assertRaises(ValueError): self.validate(data)
        data = deepcopy(self.receipt); data['cleanup'][0]['completed_commands'] += 1
        with self.assertRaises(ValueError): self.validate(data)

    def test_false_booleans_and_context_migration_fail(self):
        for label, update in [('count-overflow-A0-inline-O0-count-overflow', {'ok': 0}),
                              ('count-overflow-A0M-selected-api', e.expected_api('A0', FROZEN))]:
            spec = self.actor(label); row = deepcopy(next(r for r in self.receipt['commands'] if r['label'] == label))
            value = json.loads(row['stdout']); value.update(update); row['stdout'] = json.dumps(value)
            with self.subTest(label=label), self.assertRaises(ValueError): e.validate_actor(spec, row, None, self.receipt, FROZEN, self.prior)



if __name__ == '__main__': unittest.main()
