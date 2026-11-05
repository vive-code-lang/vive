"""Synthetic receipt/anchor tests only; no Core, Reference or Rust execution."""
from copy import deepcopy
from importlib import import_module
import io
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

e = import_module('surface.tests.host-ordering.algorithm.role_evidence')
runner = import_module('surface.tests.host-ordering.algorithm.run_roles')
provider_fixture = import_module('surface.tests.component.test_host_algorithm_receiver')
PLAN, WRAPPERS, OLD = e.contracts()
REVISION, BUILD = '1' * 40, '2' * 40
TOOLS = dict(python='/test/python', lake='/test/lake', rustc='/test/rustc', target='x86_64-unknown-linux-gnu')
OBJECTS = {p: format(i + 3, '040x') for i, p in enumerate(e.DEPENDENCIES)}
# Artificial anchor text: deliberately not an actual compiler-admission receipt.
CORE = '''import ../../../../surface/tests/host-ordering/algorithm/provider.vive
proc surface_export in val v2:Order val v3:Index v4:word v5:word v6:word v0?:word v1?:word ok = v0 v1 err =
  locals v10:word v11:word v12:word v13:word
  drop v13
  call host_names_equal v2 v3 v10 v11 v12 v13 -> b3 b4
b3:
  return ok
b4:
  return err
end
'''


def interface(item=None):
    result = provider_fixture.interface()
    if item is not None:
        roles, _, _ = e.a.observer._roles(item['wrapper'])
        formals = [dict(name=n, ty={'kind': 'word'} if k == 'word' else {'kind': 'host-record', 'name': k},
                        entry=True, ok=True, err=True, valueInput=k != 'word', loanFrom=None) for n, k in roles]
        formals += [dict(name=n, ty={'kind': 'word'}, entry=False, ok=True, err=False, loanFrom=None) for n in ('tag', 'payload')]
        result['procedures'].append(dict(name='surface_export', params=[], keyParams=[], orderParams=[], formals=formals))
    return result


def context():
    wrapper = next(w for w in WRAPPERS['wrappers'] if w['entry'] == 'compare_names')
    params = [[n, k, 'view'] if type(k) is dict else [n, k] for n, k in wrapper['api']['parameters']]
    source = e.frozen(e.SOURCE); start = source.index('{', source.index('pub compare_names(')); stop = source.index('}', start) + 1
    return dict(profile='scalar-0-readonly-host', validation='surface-check-passed', module='host_accessor_wrappers',
        entry='compare_names', revision=OBJECTS[e.SOURCE], domains={'Count': [0, 4294967295]},
        sums={'BitRead': [['Err', []], ['Ok', ['Bool']]]}, hosts=deepcopy(OLD['host_schema']), functions={
            'compare_names': dict(parameters=params, result='BitRead', body=source[start:stop], calls=['host_names_equal']),
            'host_names_equal': dict(parameters=params, result='BitRead', body='Core binding')})


def transcript():
    protected = {p: dict(kind='regular-file', canonical='$VIVE_ROOT/' + p, mode='0644', text=e.frozen(p))
                 for p in (e.SOURCE, e.PROVIDER, e.HOST)}
    data = dict(status=e.PASSED, commands=[], git_commands=[], artifacts=[], cleanup=[], recovered_allocated_bytes=0,
        artifacts_verified=True, source_execution=True, reference_execution=True, native_execution=True,
        source_revision=REVISION, core_tools_built_from=BUILD, source_objects=deepcopy(OBJECTS),
        artifacts_relative='.local/synthetic-role-receipt', coverage=deepcopy(e.COUNTS), protection=protected,
        tools=TOOLS, environment=dict(VIVE_LOOP_PROFILE=None, RUSTUP_AUTO_INSTALL='0'),
        contracts=dict(plan=PLAN, wrapper_plan=WRAPPERS, source_plan=OLD),
        freezes=[dict(path=p, revision=r) for p, r in e.FREEZES.items()],
        initializers_before=[dict(path=p, present=False) for p in e.INITIALIZERS])
    data['initializers_after'] = deepcopy(data['initializers_before']); artifacts = {}
    for spec in e.obligations(data, PLAN, WRAPPERS, OLD):
        kind, text, answer, item = spec['kind'], '', None, spec.get('unit')
        if kind == 'lean': text = 'Lean (version synthetic)\n'
        elif kind == 'rust-version': text = 'rustc synthetic\nhost: ' + TOOLS['target'] + '\n'
        elif kind == 'rust-cfg': text = 'target_pointer_width="64"\n'
        elif kind == 'provider': answer = dict(version=1, entry='$VIVE_ROOT/' + e.PROVIDER, sources=e.a.base.source_closure(), interface=interface())
        elif kind == 'check': answer = dict(status='checked', profile='scalar-0-readonly-host', functions=12, core_admission='not-run')
        elif kind == 'api': answer = e.a.expected_api(WRAPPERS, OLD, 'compare_names')
        elif kind == 'context': answer = context()
        if kind == 'admit': text = 'checked synthetic\n'
        if item:
            if kind == 'emit':
                artifact = dict(id=item['id'], core=CORE, map=dict(source='accessor-wrappers.vive', mappings=[dict(core_line=5, line=27, column=1)]))
                artifacts[item['id']] = artifact; data['artifacts'].append(artifact)
            elif kind == 'admit' and item['cohort'] == 'mutant':
                core, edit = e.mutate_core(artifacts[item['parent']]['core'], item['mutation']['argument_order'])
                artifact = dict(id=item['id'], core=core, mutation=dict(parent=item['parent'], **edit))
                artifacts[item['id']] = artifact; data['artifacts'].append(artifact)
            else: artifact = artifacts[item['id']]
            if kind == 'snapshot':
                path = '$RUN_ROOT/' + item['core_relative']
                answer = dict(version=1, entry=path, sources=[[path, artifact['core']], *e.a.base.source_closure()], interface=interface(item))
                artifact['snapshot'] = answer
            elif kind == 'reference':
                answer = e.reference_expected(item, PLAN); artifact.update(inputs=e.a.reference_inputs(item), reference=answer)
            elif kind == 'export':
                text = '// Synthetic Rust, not compiled.\n'; artifact.update(rust=text, observer=e.a.observer.render_observer(item['wrapper'], item['rows']))
            elif kind == 'native': answer = e.native_expected(item, spec['row'], PLAN)
            elif kind == 'build': data['cleanup'].append(dict(path=spec['argv'][-1], active_consumers=[], removed=True, recovered_allocated_bytes=0))
        if answer is not None: text = json.dumps(answer)
        data['commands'].append(dict(label=spec['label'], argv=spec['argv'], cwd=spec['cwd'], returncode=0,
                                    stdout=text, stderr='', protected_before=deepcopy(protected), protected_after=deepcopy(protected)))
    for i, (argv, stdout) in enumerate(e.git_obligations(data)):
        data['git_commands'].append(dict(label='git-' + str(i), argv=['git', *argv], cwd='$VIVE_ROOT', returncode=0, stdout=stdout, stderr=''))
    return data


def synthetic_git(*argv):
    if argv[:2] == ('rev-parse', '--verify') and argv[2].removesuffix('^{commit}') in (REVISION, BUILD):
        return argv[2].removesuffix('^{commit}') + '\n'
    if argv == ('diff', BUILD, REVISION, '--', 'core'): return ''
    if argv[0] == 'rev-parse' and argv[1].startswith(REVISION + ':'): return OBJECTS[argv[1].split(':', 1)[1]] + '\n'
    raise ValueError('unexpected synthetic Git request')


class HostRoleReceiverTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls): cls.receipt = transcript()

    def validate(self, data):
        with patch.object(e.a.rt, 'git_read', side_effect=synthetic_git): return e.validate_report(data, PLAN, WRAPPERS, OLD)

    def test_complete_synthetic_receipt_has_separate_cohorts(self):
        self.assertEqual(self.validate(self.receipt), e.COUNTS)
        units = e.units(PLAN, WRAPPERS)
        self.assertEqual([len(u['rows']) for u in units], [6, 6] + [1] * 10)
        self.assertEqual(len(self.receipt['commands']), 107)
        self.assertEqual(len(self.receipt['cleanup']), 14)
        self.assertEqual(len(self.receipt['git_commands']), 469)

    def test_all_mutants_change_only_three_scalar_operands(self):
        for p, expected in zip(PLAN['permutation_witnesses']['nonidentity'],
            ('v10 v12 v11', 'v11 v10 v12', 'v11 v12 v10', 'v12 v10 v11', 'v12 v11 v10')):
            changed, edit = e.mutate_core(CORE, p['argument_order'])
            self.assertEqual(edit['after'], '  call host_names_equal v2 v3 ' + expected + ' v13 -> b3 b4\n')
            self.assertEqual(changed.replace(edit['after'], edit['before']), CORE)
        for item in e.units(PLAN, WRAPPERS)[2:]:
            self.assertEqual(Path(item['core_relative']).parent, Path(item['parent']))
            self.assertEqual(e.reference_expected(item, PLAN)[0]['words'], [1, 0])
        self.assertEqual(e.reference_expected(e.units(PLAN, WRAPPERS)[0], PLAN)[0]['words'], [1, 1])

    def test_anchor_refuses_ambiguous_alias_or_output_edits(self):
        changed = [CORE + CORE, CORE.replace('surface_export', 'other'), CORE.replace('  drop v13\n', ''),
                   CORE.replace('v10 v11 v12 v13 ->', 'v10 v11 v13 v13 ->'),
                   CORE.replace('  call host_names_equal', '  call wrong'), CORE.replace('end\n', '')]
        for text in changed:
            with self.subTest(text=text), self.assertRaises(ValueError): e.mutate_core(text, ['field', 'segment', 'condition'])
        with self.assertRaises(ValueError): e.mutate_core(CORE, ['condition', 'segment', 'field'])

    def test_missing_refused_or_reordered_mutant_admission_rejects(self):
        for action in ('missing', 'refused', 'reordered'):
            data = deepcopy(self.receipt); index = next(i for i, r in enumerate(data['commands']) if r['label'] == 'inline-mutant-021-admit')
            if action == 'missing': data['commands'].pop(index)
            elif action == 'refused': data['commands'][index].update(returncode=65, stdout='', stderr='Core refused')
            else: data['commands'][index:index + 2] = data['commands'][index:index + 2][::-1]
            with self.subTest(action=action), self.assertRaises(ValueError): self.validate(data)

    def test_wrong_mutant_native_behavior_or_trap_cannot_count(self):
        for answer in ({'ok': True, 'words': [1, 1]}, {'ok': False, 'words': []}, {'ok': True, 'words': [0, 0]}):
            data = deepcopy(self.receipt); row = next(r for r in data['commands'] if r['label'] == 'inline-mutant-021-O3-roles-012-match')
            value = json.loads(row['stdout']); value.update(answer); row['stdout'] = json.dumps(value)
            with self.subTest(answer=answer), self.assertRaises(ValueError): self.validate(data)

    def test_raw_reference_and_summary_cannot_both_hide_wrong_answer(self):
        data = deepcopy(self.receipt); artifact = next(a for a in data['artifacts'] if a['id'] == 'inline-mutant-021')
        artifact['reference'][0]['words'] = [1, 1]
        next(r for r in data['commands'] if r['label'] == 'inline-mutant-021-reference')['stdout'] = json.dumps(artifact['reference'])
        with self.assertRaises(ValueError): self.validate(data)

    def test_additional_mutant_body_change_or_abi_change_rejects(self):
        for part in ('core', 'interface', 'localization'):
            data = deepcopy(self.receipt); artifact = next(a for a in data['artifacts'] if a['id'] == 'inline-mutant-021')
            if part == 'core': artifact['core'] = artifact['core'].replace('return err', 'return ok')
            elif part == 'interface': artifact['snapshot']['interface']['procedures'][-1]['formals'][0]['ty']['name'] = 'Index'
            else: artifact['mutation']['before'] = artifact['mutation']['after']
            with self.subTest(part=part), self.assertRaises(ValueError): self.validate(data)

    def test_provider_closure_input_and_observer_are_bound(self):
        for part in ('closure', 'input', 'observer'):
            data = deepcopy(self.receipt); artifact = data['artifacts'][0]
            if part == 'closure': artifact['snapshot']['sources'][1][1] += '\n'
            elif part == 'input': artifact['inputs'][0]['inputs'][3]['value'] = 2
            else: artifact['observer'] = artifact['observer'].replace('evaluate(order,index,condition,segment,field)', 'evaluate(order,index,field,segment,condition)')
            with self.subTest(part=part), self.assertRaises(ValueError): self.validate(data)

    def test_context_schema_and_selected_role_order_are_bound(self):
        data = deepcopy(self.receipt); row = next(r for r in data['commands'] if r['label'] == 'source-context')
        value = json.loads(row['stdout']); value['functions']['host_names_equal']['parameters'][-2:] = value['functions']['host_names_equal']['parameters'][-2:][::-1]
        row['stdout'] = json.dumps(value)
        with self.assertRaises(ValueError): self.validate(data)

    def test_missing_raw_guards_streams_cleanup_and_false_booleans_reject(self):
        changes = [lambda d: d['git_commands'].pop(), lambda d: d['commands'][0].pop('stderr'),
                   lambda d: d['commands'][0].update(returncode=False), lambda d: d.update(artifacts_verified=1),
                   lambda d: d['cleanup'].pop(), lambda d: d['cleanup'][0].update(active_consumers=[123]),
                   lambda d: d['source_objects'].update({e.SOURCE: 'f' * 40})]
        for change in changes:
            data = deepcopy(self.receipt); change(data)
            with self.subTest(change=change), self.assertRaises(ValueError): self.validate(data)

    def test_duplicate_json_fields_are_refused(self):
        with self.assertRaises(ValueError): e.decode('{"ok":true,"ok":false}')

    def test_startup_failure_retains_diagnostic_without_running_a_tool(self):
        with tempfile.TemporaryDirectory(dir=e.ROOT / '.local') as temporary:
            out = Path(temporary) / 'failed'
            args = ['run_roles.py', '--lake', '/test/lake', '--core-tools-built-from', BUILD, '--artifacts', str(out)]
            error = FileNotFoundError('synthetic missing Git'); error.stdout = 'startup stdout'; error.stderr = 'startup stderr'
            with patch('sys.argv', args), patch.dict('os.environ', {}, clear=True), patch.object(runner, 'run_process', side_effect=error), patch('sys.stderr', new=io.StringIO()):
                self.assertEqual(runner.main(), 1)
            data = json.loads((out / 'report.json').read_text())
            self.assertEqual(data['status'], 'failed'); self.assertEqual(data['commands'], [])
            self.assertEqual(data['git_commands'][0]['outcome'], 'FileNotFoundError')
            self.assertEqual(data['git_commands'][0]['stdout'], 'startup stdout')
            self.assertEqual(data['git_commands'][0]['stderr'], 'startup stderr')


if __name__ == '__main__': unittest.main()
