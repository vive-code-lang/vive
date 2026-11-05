"""Pure first-cohort receipt controls; no compiler or runtime qualification."""
from copy import deepcopy
from importlib import import_module
import json
from pathlib import Path
import io
import subprocess
import tempfile
import unittest
from unittest.mock import patch

e = import_module('surface.tests.host-ordering.algorithm.evidence')
runner = import_module('surface.tests.host-ordering.algorithm.run_algorithm')
PLAN, OLD, BEHAVIOR = e.contracts()
REVISION, BUILD = '1' * 40, '2' * 40
TOOLS = dict(python='/test/python', lake='/test/lake', rustc='/test/rustc', target='x86_64-unknown-linux-gnu')
OBJECTS = {name: format(i + 3, '040x') for i, name in enumerate(e.DEPENDENCIES)}


def interface(item=None):
    result = dict(nominals=[dict(name=row['name'], params=[], resource=False, hostOwned=False, anchor=None,
                  constructible=True, hostView=True, fields=[dict(name=f['name'], ty=deepcopy(f['type'])) for f in row['fields']])
                  for row in OLD['host_schema']], procedures=[dict(name='ordering_host')])
    for name, inputs in e.SIGNATURES.items():
        formals = [dict(name=n, ty={'kind': 'word'} if kind == 'word' else {'kind': 'host-record', 'name': kind},
                        entry=True, ok=True, err=True, valueInput=True, loanFrom=None) for n, kind in inputs]
        formals.append(dict(name='result', ty={'kind': 'word'}, entry=False, ok=True, err=False, loanFrom=None))
        result['procedures'].append(dict(name=name, params=[], keyParams=[], orderParams=[], formals=formals))
    if item:
        result['procedures'].append(dict(name='surface_export', params=[], keyParams=[], orderParams=[], formals=[
            dict(name='order', ty={'kind': 'host-record', 'name': 'Order'}, entry=True, ok=True, err=True, valueInput=True, loanFrom=None),
            dict(name='index', ty={'kind': 'host-record', 'name': 'Index'}, entry=True, ok=True, err=True, valueInput=True, loanFrom=None),
            dict(name='tag', ty={'kind': 'word'}, entry=False, ok=True, err=False, loanFrom=None),
            dict(name='payload', ty={'kind': 'word'}, entry=False, ok=True, err=False, loanFrom=None)]))
    return result


def transcript():
    """Artificial transcripts are bookkeeping fixtures, never actual gate evidence."""
    data = dict(status=e.PASSED, source_revision=REVISION, core_tools_built_from=BUILD, source_objects=deepcopy(OBJECTS),
                artifacts_relative='.local/synthetic-host-algorithm', coverage=deepcopy(e.COUNTS), environment=dict(VIVE_LOOP_PROFILE=None, RUSTUP_AUTO_INSTALL='0'),
                source_execution=True, reference_execution=True, native_execution=True, artifacts_verified=True,
                separate_cohorts=dict(accessor16='unrun', controlled8='unrun', ordinary_errors6='unrun', misuse='unrun'),
                contracts=dict(plan=PLAN, source_plan=OLD, behavior=BEHAVIOR), commands=[], artifacts=[], git_commands=[], cleanup=[], recovered_allocated_bytes=0,
                freezes=[dict(path=path, revision=revision) for path, revision in e.FREEZES.items()], tools=TOOLS)
    protected = {path: dict(kind='regular-file', canonical='$VIVE_ROOT/' + path, mode='0644', text=e.frozen(path)) for path in (e.SOURCE, e.PROVIDER, e.HOST)}
    data['protection'] = protected; artifacts = {}
    data['initializers_before'] = [dict(path=path, present=False) for path in e.INITIALIZERS]
    data['initializers_after'] = deepcopy(data['initializers_before'])
    for spec in e.obligations(data, PLAN, OLD, BEHAVIOR):
        kind = spec['kind']; text = ''; answer = None; item = spec.get('unit')
        if kind == 'lean': text = 'Lean (version synthetic)\n'
        elif kind == 'rust-version': text = 'rustc synthetic\nhost: ' + TOOLS['target'] + '\n'
        elif kind == 'rust-cfg': text = 'target_pointer_width="64"\n'
        elif kind == 'admit': text = 'checked synthetic\n'
        elif kind == 'provider': answer = dict(version=1, entry='$VIVE_ROOT/' + e.PROVIDER, sources=e.source_closure(), interface=interface())
        elif kind == 'check': answer = dict(status='checked', profile='scalar-0-readonly-host', functions=7, core_admission='not-run')
        elif kind == 'api': answer = e.expected_api(OLD)
        elif kind == 'context':
            source = e.frozen(e.SOURCE); start = source.index('pub run(')
            answer = dict(profile='scalar-0-readonly-host', validation='surface-check-passed', module='host_algorithm', hosts=OLD['host_schema'],
                revision=OBJECTS[e.SOURCE],
                domains={'Count': [0, 4294967295], 'Code': [0, 2]}, sums={'CountRead': [['Err', []], ['Ok', ['Count']]],
                'BitRead': [['Err', []], ['Ok', ['Bool']]], 'Reply': [['Err', ['Code']], ['Ok', ['Code']]]}, functions={'run': dict(
                parameters=[['order', {'host': 'Order'}, 'view'], ['index', {'host': 'Index'}, 'view']], result='Reply', calls=list(e.SIGNATURES),
                body=source[source.index('{', start):source.rfind('}') + 1])})
            for name, inputs in e.SIGNATURES.items():
                answer['functions'][name] = dict(parameters=[[formal, 'Count'] if kind == 'word' else [formal, {'host': kind}, 'view'] for formal, kind in inputs],
                    result=e.RESULTS[name], body='Core binding')
        else:
            if kind == 'emit':
                artifact = dict(id=item['id'], core='proc surface_export in val order:Order val index:Index tag?:word payload?:word ok = tag payload err =\n  set tag 1\n  set payload 0\n  return ok\nend\n',
                                map=dict(source='source.vive', mappings=[dict(core_line=2, line=17, column=1)]))
                artifacts[item['id']] = artifact; data['artifacts'].append(artifact)
            else: artifact = artifacts[item['id']]
            if kind == 'snapshot':
                entry = '$RUN_ROOT/' + item['id'] + '/generated.vive'
                answer = dict(version=1, entry=entry, sources=[[entry, artifact['core']], *e.source_closure()], interface=interface(item))
                artifact['snapshot'] = answer
            elif kind == 'reference':
                answer = e.reference_expected(BEHAVIOR); artifact.update(inputs=e.rt.reference_inputs(item), reference=answer)
            elif kind == 'export':
                text = '// Artificial Rust: not compiled.\n'; artifact.update(rust=text, observer=e.rt.render_observer(item))
            elif kind == 'native': answer = e.native_expected(spec['row'])
            elif kind == 'build': data['cleanup'].append(dict(path=spec['argv'][-1], removed=True, active_consumers=[], recovered_allocated_bytes=0))
        if answer is not None: text = json.dumps(answer)
        data['commands'].append(dict(label=spec['label'], argv=spec['argv'], cwd=spec['cwd'], returncode=0, stdout=text, stderr='',
                                     protected_before=deepcopy(protected), protected_after=deepcopy(protected)))
    for i, (argv, stdout) in enumerate(e.git_obligations(data)):
        data['git_commands'].append(dict(label='git-' + str(i), argv=['git', *argv], cwd='$VIVE_ROOT', returncode=0, stdout=stdout, stderr=''))
    return data


def synthetic_git(*argv):
    if argv[:2] == ('rev-parse', '--verify'):
        revision = argv[2].removesuffix('^{commit}')
        if revision in (REVISION, BUILD): return revision + '\n'
    if argv == ('diff', BUILD, REVISION, '--', 'core'): return ''
    if argv[0] == 'rev-parse' and argv[1].startswith(REVISION + ':'): return OBJECTS[argv[1].split(':', 1)[1]] + '\n'
    raise ValueError('unknown synthetic algorithm Git evidence')


class HostAlgorithmReceiver(unittest.TestCase):
    @classmethod
    def setUpClass(cls): cls.receipt = transcript()

    def validate(self, data):
        with patch.object(e.rt, 'git_read', side_effect=synthetic_git): return e.validate_report(data, PLAN, OLD, BEHAVIOR)

    def test_synthetic_first_cohort_is_complete_and_separate(self):
        self.assertEqual(self.validate(self.receipt), dict(Source_implementations=1, styles=2, Reference=72, native=144, builds=4, commands=167, separate_cohorts='unrun'))
        self.assertEqual(len(self.receipt['commands']), 167)

    def test_answers_are_frozen_codes_not_derived_policy(self):
        rows = {r['id']: r for r in e.reference_expected(BEHAVIOR)}
        self.assertEqual(rows['empty-both']['words'], [1, 0])
        self.assertEqual(rows['one-ascending-forward']['words'], [1, 1])
        self.assertEqual(rows['ascending-request-descending-index']['words'], [1, 2])

    def test_direct_or_hidden_policy_delegation_is_rejected(self):
        source, provider = e.frozen(e.SOURCE), e.frozen(e.PROVIDER)
        for kind in ('source', 'provider', 'generated', 'outside'):
            src, pro = source, provider
            gen = 'proc surface_export in out?:word ok = out err =\n  set out 0\n  return ok\nend\n'
            if kind == 'source': src += '\nreturn ordering_host(order, index);\n'
            elif kind == 'provider': pro += '\n  call ordering_host order index result ?\n'
            elif kind == 'generated': gen += '\n  call ordering_host order index out ?\n'
            else: gen += '\n  call policy_alias order index out ?\n'
            with self.subTest(kind=kind), self.assertRaises(ValueError): e.audit_bodies(src, pro, gen)

    def test_missing_duplicate_failed_or_misdirected_actors_refuse(self):
        for kind in ('missing', 'duplicate', 'status', 'streams', 'argv', 'cwd'):
            data = deepcopy(self.receipt)
            if kind == 'missing': data['commands'].pop()
            elif kind == 'duplicate': data['commands'].append(deepcopy(data['commands'][0]))
            elif kind == 'status': data['commands'][-1]['returncode'] = 1
            elif kind == 'streams': data['commands'][-1]['stdout'] = None
            elif kind == 'argv': data['commands'][-1]['argv'][-1] = '$RUN_ROOT/other.vive'
            else: data['commands'][-1]['cwd'] = '$RUN_ROOT'
            with self.subTest(kind=kind), self.assertRaises(ValueError): self.validate(data)

    def test_correlated_wrong_reference_and_native_answers_do_not_replace_codes(self):
        for kind in ('reference', 'native'):
            data = deepcopy(self.receipt); label = 'inline-reference' if kind == 'reference' else 'inline-O0-empty-both'
            row = next(c for c in data['commands'] if c['label'] == label); answer = json.loads(row['stdout'])
            if kind == 'reference': answer[0]['words'] = [0, 0]; data['artifacts'][0]['reference'] = answer
            else: answer['words'] = [0, 0]
            row['stdout'] = json.dumps(answer)
            with self.subTest(kind=kind), self.assertRaises(ValueError): self.validate(data)

    def test_accessor_names_val_roles_masks_and_host_authority_are_exact(self):
        for kind in ('name', 'val', 'err', 'host'):
            data = deepcopy(self.receipt)
            for label in ('provider-before', 'provider-after'):
                row = next(c for c in data['commands'] if c['label'] == label); answer = json.loads(row['stdout'])
                proc = next(x for x in answer['interface']['procedures'] if x['name'] == 'host_order_path_length')
                if kind == 'name': proc['formals'][1]['name'] = 'position'
                elif kind == 'val': proc['formals'][1]['valueInput'] = False
                elif kind == 'err': proc['formals'][-1]['err'] = True
                else: answer['interface']['nominals'][0]['hostView'] = 1
                row['stdout'] = json.dumps(answer)
            with self.subTest(kind=kind), self.assertRaises(ValueError): self.validate(data)

    def test_context_callee_contract_and_source_only_revision_cannot_change(self):
        for kind in ('revision', 'parameter', 'result', 'body', 'closure'):
            data = deepcopy(self.receipt); row = next(c for c in data['commands'] if c['label'] == 'source-context')
            answer = json.loads(row['stdout'])
            if kind == 'revision': answer['revision'] = '0' * 40
            elif kind == 'parameter': answer['functions']['host_order_path_length']['parameters'][1] = ['position', 'Count']
            elif kind == 'result': answer['functions']['host_order_desc']['result'] = 'CountRead'
            elif kind == 'body': answer['functions']['host_names_equal']['body'] = 'omitted'
            else: answer['functions'].pop('host_index_desc')
            row['stdout'] = json.dumps(answer)
            with self.subTest(kind=kind), self.assertRaises(ValueError): self.validate(data)

    def test_artifact_source_input_tape_and_observer_are_bound(self):
        for kind in ('core', 'tape', 'observer', 'source'):
            data = deepcopy(self.receipt)
            if kind == 'core': data['artifacts'][0]['core'] += '# changed\n'
            elif kind == 'tape': data['artifacts'][0]['inputs'][0]['procedure'] = 'ordering_host'
            elif kind == 'observer': data['artifacts'][0]['observer'] += '// changed\n'
            else: data['protection'][e.SOURCE]['text'] += '// changed\n'
            with self.subTest(kind=kind), self.assertRaises(ValueError): self.validate(data)

    def test_separate_cohorts_artifact_status_pins_and_cleanup_cannot_be_promoted(self):
        for kind in ('cohort', 'artifact', 'pin', 'guard', 'cleanup', 'counter'):
            data = deepcopy(self.receipt)
            if kind == 'cohort': data['separate_cohorts']['accessor16'] = 'passed'
            elif kind == 'artifact': data['artifacts_verified'] = False
            elif kind == 'pin': data['source_revision'] = 'HEAD'
            elif kind == 'guard': data['git_commands'][3]['argv'][-1] = 'surface/tests/host-ordering'
            elif kind == 'cleanup': data['cleanup'][0]['active_consumers'] = [123]
            else: data['coverage']['native_observations'] = 143
            with self.subTest(kind=kind), self.assertRaises(ValueError): self.validate(data)

    def test_running_or_failed_receipts_and_duplicate_json_never_pass(self):
        for status in ('running', 'failed'):
            data = deepcopy(self.receipt); data['status'] = status
            with self.subTest(status=status), self.assertRaises(ValueError): self.validate(data)
        with self.assertRaises(ValueError): e.decode('{"status":"failed","status":"passed"}')

    def test_equal_content_symlink_artifact_substitution_is_refused(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary); original = root / 'original'; link = root / 'link'
            original.write_text('same bytes'); link.symlink_to(original.name)
            self.assertEqual(runner.read_regular(original), 'same bytes')
            with self.assertRaises(ValueError): runner.read_regular(link)

    def test_runner_retains_partial_streams_when_failure_capture_also_fails(self):
        initial = runner.implementation_state()
        def process(argv, **kwargs):
            args = list(map(str, argv))
            if args[0] != 'git':
                raise subprocess.TimeoutExpired(args, 180, output='partial actor stdout', stderr='partial actor stderr')
            request = args[1:]
            if request == ['rev-parse', 'HEAD']: text = REVISION + '\n'
            elif request[:2] == ['rev-parse', '--verify']: text = BUILD + '\n'
            elif request[0] in ('status', 'diff'): text = ''
            elif request[0] == 'check-ignore': text = request[1] + '\n'
            elif request[0] == 'show': text = e.frozen(request[1].split(':', 1)[1])
            else: text = OBJECTS[request[1].split(':', 1)[1]] + '\n'
            return subprocess.CompletedProcess(args, 0, stdout=text, stderr='')
        with tempfile.TemporaryDirectory(prefix='algorithm-failure-', dir=e.ROOT / '.local') as temporary:
            output = Path(temporary) / 'receipt'
            argv = ['run_algorithm.py', '--lake', '/test/lake', '--rustc', '/test/rustc', '--core-tools-built-from', BUILD, '--artifacts', str(output)]
            with (
                patch.object(runner, 'run_process', side_effect=process),
                patch.object(runner, 'implementation_state',
                             side_effect=[initial, initial, ValueError('post-failure capture failed')]),
                patch.object(runner.shutil, 'which', side_effect=lambda value: '/test/' + Path(value).name),
                patch.dict(runner.os.environ, {}, clear=True),
                patch('sys.argv', argv), patch('sys.stderr', io.StringIO()),
            ):
                self.assertEqual(runner.main(), 1)
            report = json.loads((output / 'report.json').read_text())
            self.assertEqual(report['status'], 'failed')
            self.assertEqual(len(report['commands']), 1)
            actor = report['commands'][0]
            self.assertEqual((actor['stdout'], actor['stderr']), ('partial actor stdout', 'partial actor stderr'))
            self.assertEqual(actor['outcome'], 'TimeoutExpired')
            self.assertIn('capture failed', actor['protected_after_error'])
            self.assertFalse(report['source_execution'])


if __name__ == '__main__': unittest.main()
