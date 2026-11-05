"""Synthetic accessor receipt controls; no compiler or runtime qualification."""
from copy import deepcopy
from importlib import import_module
import io
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

e = import_module('surface.tests.host-ordering.algorithm.accessor_evidence')
runner = import_module('surface.tests.host-ordering.algorithm.run_accessors')
provider_fixture = import_module('surface.tests.component.test_host_algorithm_receiver')
PLAN, OLD, BEHAVIOR = e.contracts()
REVISION, BUILD = '1' * 40, '2' * 40
TOOLS = dict(python='/test/python', lake='/test/lake', rustc='/test/rustc', target='x86_64-unknown-linux-gnu')
OBJECTS = {name: format(index + 3, '040x') for index, name in enumerate(e.DEPENDENCIES)}


def interface(item=None):
    result = provider_fixture.interface()
    if item is not None:
        roles, _, _ = e.observer._roles(item['wrapper'])
        formals = [dict(name=name, ty={'kind': 'word'} if kind == 'word' else {'kind': 'host-record', 'name': kind},
                        entry=True, ok=True, err=True, valueInput=kind != 'word', loanFrom=None) for name, kind in roles]
        formals += [dict(name=name, ty={'kind': 'word'}, entry=False, ok=True, err=False, loanFrom=None) for name in ('tag', 'payload')]
        result['procedures'].append(dict(name='surface_export', params=[], keyParams=[], orderParams=[], formals=formals))
    return result


def context():
    functions = {}
    source = e.frozen(e.SOURCE)
    for wrapper in PLAN['wrappers']:
        roles, _, _ = e.observer._roles(wrapper)
        parameters = [[name, 'Count'] if kind == 'word' else [name, {'host': kind}, 'view'] for name, kind in roles]
        entry, accessor = wrapper['entry'], wrapper['accessor']
        left = source.index('{', source.index('pub ' + entry + '(')); right = source.index('}', left) + 1
        functions[entry] = dict(parameters=parameters, result=wrapper['api']['result'], body=source[left:right], calls=[accessor])
        functions[accessor] = dict(parameters=parameters, result=wrapper['api']['result'], body='Core binding')
    return dict(profile='scalar-0-readonly-host', validation='surface-check-passed', module='host_accessor_wrappers',
                revision=OBJECTS[e.SOURCE], domains=deepcopy(PLAN['api_common']['domains']),
                sums=deepcopy(PLAN['api_common']['sums']), hosts=deepcopy(OLD['host_schema']), functions=functions)


def transcript():
    """Artificial bookkeeping fixture, deliberately not executable qualification."""
    protected = {path: dict(kind='regular-file', canonical='$VIVE_ROOT/' + path, mode='0644', text=e.frozen(path))
                 for path in (e.SOURCE, e.PROVIDER, e.HOST)}
    data = dict(status=e.PASSED, source_revision=REVISION, core_tools_built_from=BUILD, source_objects=deepcopy(OBJECTS),
                artifacts_relative='.local/synthetic-host-accessors', coverage=deepcopy(e.COUNTS),
                environment=dict(VIVE_LOOP_PROFILE=None, RUSTUP_AUTO_INSTALL='0'), source_execution=True,
                reference_execution=True, native_execution=True, artifacts_verified=True, separate_cohorts=deepcopy(e.SEPARATE),
                contracts=dict(plan=PLAN, source_plan=OLD, behavior=BEHAVIOR), protection=protected,
                freezes=[dict(path=path, revision=revision) for path, revision in e.FREEZES.items()], tools=TOOLS,
                commands=[], git_commands=[], artifacts=[], cleanup=[], recovered_allocated_bytes=0,
                initializers_before=[dict(path=path, present=False) for path in e.INITIALIZERS])
    data['initializers_after'] = deepcopy(data['initializers_before']); artifacts = {}
    for spec in e.obligations(data, PLAN, OLD, BEHAVIOR):
        kind = spec['kind']; text = ''; answer = None; item = spec.get('unit')
        if kind == 'lean': text = 'Lean (version synthetic)\n'
        elif kind == 'rust-version': text = 'rustc synthetic\nhost: ' + TOOLS['target'] + '\n'
        elif kind == 'rust-cfg': text = 'target_pointer_width="64"\n'
        elif kind == 'admit': text = 'checked synthetic\n'
        elif kind == 'provider': answer = dict(version=1, entry='$VIVE_ROOT/' + e.PROVIDER, sources=e.base.source_closure(), interface=interface())
        elif kind == 'check': answer = dict(status='checked', profile='scalar-0-readonly-host', functions=12, core_admission='not-run')
        elif kind == 'api': answer = e.expected_api(PLAN, OLD, spec.get('entry'))
        elif kind == 'context': answer = context()
        else:
            if kind == 'emit':
                artifact = dict(id=item['id'], core='proc surface_export in value?:word ok = value err =\n  set value 0\n  return ok\nend\n',
                                map=dict(source='accessor-wrappers.vive', mappings=[dict(core_line=2, line=17, column=1)]))
                artifacts[item['id']] = artifact; data['artifacts'].append(artifact)
            else: artifact = artifacts[item['id']]
            if kind == 'snapshot':
                entry = '$RUN_ROOT/' + item['id'] + '/generated.vive'
                answer = dict(version=1, entry=entry, sources=[[entry, artifact['core']], *e.base.source_closure()], interface=interface(item))
                artifact['snapshot'] = answer
            elif kind == 'reference':
                answer = e.reference_expected(item, PLAN); artifact.update(inputs=e.reference_inputs(item), reference=answer)
            elif kind == 'export':
                text = '// Artificial Rust: not compiled.\n'; artifact.update(rust=text, observer=e.observer.render_observer(item['wrapper'], item['rows']))
            elif kind == 'native': answer = e.native_expected(spec['row'], PLAN)
            elif kind == 'build': data['cleanup'].append(dict(path=spec['argv'][-1], removed=True, active_consumers=[], recovered_allocated_bytes=0))
        if answer is not None: text = json.dumps(answer)
        data['commands'].append(dict(label=spec['label'], argv=spec['argv'], cwd=spec['cwd'], returncode=0, stdout=text, stderr='',
                                     protected_before=deepcopy(protected), protected_after=deepcopy(protected)))
    for index, (argv, stdout) in enumerate(e.git_obligations(data)):
        data['git_commands'].append(dict(label='git-' + str(index), argv=['git', *argv], cwd='$VIVE_ROOT', returncode=0, stdout=stdout, stderr=''))
    return data


def synthetic_git(*argv):
    if argv[:2] == ('rev-parse', '--verify'):
        revision = argv[2].removesuffix('^{commit}')
        if revision in (REVISION, BUILD): return revision + '\n'
    if argv == ('diff', BUILD, REVISION, '--', 'core'): return ''
    if argv[0] == 'rev-parse' and argv[1].startswith(REVISION + ':'): return OBJECTS[argv[1].split(':', 1)[1]] + '\n'
    raise ValueError('unknown synthetic accessor Git evidence')


class HostAccessorReceiver(unittest.TestCase):
    @classmethod
    def setUpClass(cls): cls.receipt = transcript()

    def validate(self, data):
        with patch.object(e.rt, 'git_read', side_effect=synthetic_git): return e.validate_report(data, PLAN, OLD, BEHAVIOR)

    def test_synthetic_complete_cohort_keeps_other_packets_unrun(self):
        self.assertEqual(self.validate(self.receipt), dict(wrappers=6, ordinary_literals=16, entry_boundaries=1, styles=2,
            Reference=34, native=68, builds=24, commands=167, separate_cohorts='unrun'))
        self.assertEqual(len(self.receipt['commands']), 167)

    def test_only_selected_roots_and_scalar_words_enter_each_tape(self):
        units = e.units(PLAN, BEHAVIOR)
        order = next(u for u in units if u['id'] == 'inline-read_order_desc')
        index = next(u for u in units if u['id'] == 'inline-read_index_count')
        names = next(u for u in units if u['id'] == 'inline-compare_names')
        self.assertEqual([v['kind'] for v in e.reference_inputs(order)[0]['inputs']], ['record', 'word'])
        self.assertEqual([v['name'] for v in e.reference_inputs(index)[0]['inputs']], ['Index'])
        self.assertEqual([v['kind'] for v in e.reference_inputs(names)[0]['inputs']], ['record', 'record', 'word', 'word', 'word'])
        regions = e.reference_expected(index, PLAN)[0]['byte_regions']
        self.assertEqual(regions, [[97]])  # Index only: the unused Order text is absent.

    def test_nullary_error_bool_and_boundary_words_are_distinct(self):
        rows = {r['id']: r for item in e.units(PLAN, BEHAVIOR) for r in e.reference_expected(item, PLAN)}
        self.assertEqual(rows['names-after-nul-differ']['words'], [1, 0])
        self.assertEqual(rows['missing-segment']['words'], [0, 0])
        self.assertEqual((rows['full-word-index']['ok'], rows['full-word-index']['words'], rows['full-word-index']['fault']), (False, [], None))
        changed = deepcopy(PLAN); changed['cases'][5]['source']['payload'] = [1]
        with self.assertRaises(ValueError): e.literals(changed)

    def test_full_and_selected_api_closures_are_exact(self):
        full = e.expected_api(PLAN, OLD); index = e.expected_api(PLAN, OLD, 'read_index_count')
        self.assertEqual(len(full['functions']), 6)
        self.assertEqual([h['name'] for h in index['hosts']], ['Index', 'IndexField'])
        self.assertEqual(index['domains'], {'Count': [0, 4294967295]})
        self.assertEqual(list(index['sums']), ['CountRead'])
        for label in ('source-api-full', 'source-api-read_index_count'):
            changed = deepcopy(self.receipt); row = next(c for c in changed['commands'] if c['label'] == label)
            answer = json.loads(row['stdout']); answer['hosts'].reverse(); row['stdout'] = json.dumps(answer)
            with self.subTest(label=label), self.assertRaises(ValueError): self.validate(changed)

    def test_context_revision_callee_signature_body_and_closure_are_bound(self):
        for kind in ('revision', 'parameter', 'result', 'body', 'missing'):
            data = deepcopy(self.receipt); row = next(c for c in data['commands'] if c['label'] == 'source-context'); answer = json.loads(row['stdout'])
            if kind == 'revision': answer['revision'] = 'f' * 40
            elif kind == 'parameter': answer['functions']['host_order_desc']['parameters'][1][1] = 'Bool'
            elif kind == 'result': answer['functions']['host_order_desc']['result'] = 'CountRead'
            elif kind == 'body': answer['functions']['host_names_equal']['body'] = 'omitted'
            else: answer['functions'].pop('read_index_desc')
            row['stdout'] = json.dumps(answer)
            with self.subTest(kind=kind), self.assertRaises(ValueError): self.validate(data)

    def test_export_abi_preserves_role_order_without_requiring_scalar_val(self):
        item = next(u for u in e.units(PLAN, BEHAVIOR) if u['id'] == 'shared-compare_names')
        admitted = interface(item); e.check_declaration(admitted, item, OLD)
        for kind in ('host-val', 'swap', 'output', 'loan'):
            changed = deepcopy(admitted); proc = changed['procedures'][-1]
            if kind == 'host-val': proc['formals'][0]['valueInput'] = False
            elif kind == 'swap': proc['formals'][0], proc['formals'][2] = proc['formals'][2], proc['formals'][0]
            elif kind == 'output': proc['formals'][-1]['err'] = True
            else: proc['formals'][0]['loanFrom'] = 'index'
            with self.subTest(kind=kind), self.assertRaises(ValueError): e.check_declaration(changed, item, OLD)

    def test_correlated_wrong_reference_or_native_does_not_replace_literals(self):
        for kind in ('reference', 'native'):
            data = deepcopy(self.receipt); label = 'inline-read_order_count-reference' if kind == 'reference' else 'inline-read_order_count-O0-count-empty-order'
            row = next(c for c in data['commands'] if c['label'] == label); answer = json.loads(row['stdout'])
            if kind == 'reference': answer[0]['words'] = [0, 0]; data['artifacts'][0]['reference'] = answer
            else: answer['words'] = [0, 0]
            row['stdout'] = json.dumps(answer)
            with self.subTest(kind=kind), self.assertRaises(ValueError): self.validate(data)

    def test_actor_coverage_status_streams_and_routing_are_exact(self):
        for kind in ('missing', 'duplicate', 'status', 'streams', 'argv', 'cwd'):
            data = deepcopy(self.receipt)
            if kind == 'missing': data['commands'].pop()
            elif kind == 'duplicate': data['commands'].append(deepcopy(data['commands'][0]))
            elif kind == 'status': data['commands'][-1]['returncode'] = 1
            elif kind == 'streams': data['commands'][-1]['stdout'] = None
            elif kind == 'argv': data['commands'][-1]['argv'][-1] = '$RUN_ROOT/other.vive'
            else: data['commands'][-1]['cwd'] = '$RUN_ROOT'
            with self.subTest(kind=kind), self.assertRaises(ValueError): self.validate(data)

    def test_artifacts_source_tapes_observers_and_protection_are_bound(self):
        for kind in ('core', 'tape', 'observer', 'source'):
            data = deepcopy(self.receipt)
            if kind == 'core': data['artifacts'][0]['core'] += '# changed\n'
            elif kind == 'tape': data['artifacts'][0]['inputs'][0]['procedure'] = 'ordering_host'
            elif kind == 'observer': data['artifacts'][0]['observer'] += '// changed\n'
            else: data['protection'][e.SOURCE]['text'] += '// changed\n'
            with self.subTest(kind=kind), self.assertRaises(ValueError): self.validate(data)

    def test_incomplete_pins_guards_cohorts_and_cleanup_never_qualify(self):
        for kind in ('running', 'failed', 'pin', 'guard', 'cleanup', 'counter', 'cohort', 'verified'):
            data = deepcopy(self.receipt)
            if kind in ('running', 'failed'): data['status'] = kind
            elif kind == 'pin': data['source_revision'] = 'HEAD'
            elif kind == 'guard': data['git_commands'][3]['argv'][-1] = 'surface/tests/host-ordering'
            elif kind == 'cleanup': data['cleanup'][0]['active_consumers'] = [123]
            elif kind == 'counter': data['coverage']['native_observations'] = 67
            elif kind == 'cohort': data['separate_cohorts']['ordinary_errors6'] = 'passed'
            else: data['artifacts_verified'] = False
            with self.subTest(kind=kind), self.assertRaises(ValueError): self.validate(data)
        with self.assertRaises(ValueError): e.decode('{"status":"failed","status":"passed"}')

    def test_equal_content_symlink_substitution_is_refused(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary); original = root / 'original'; link = root / 'link'
            original.write_text('same bytes'); link.symlink_to(original.name)
            self.assertEqual(runner.read_regular(original), 'same bytes')
            with self.assertRaises(ValueError): runner.read_regular(link)

    def test_failure_keeps_partial_streams_even_if_protection_capture_fails(self):
        initial = runner.implementation_state()
        def process(argv, **kwargs):
            args = list(map(str, argv))
            if args[0] != 'git': raise subprocess.TimeoutExpired(args, 180, output='partial actor stdout', stderr='partial actor stderr')
            request = args[1:]
            if request == ['rev-parse', 'HEAD']: text = REVISION + '\n'
            elif request[:2] == ['rev-parse', '--verify']: text = BUILD + '\n'
            elif request[0] in ('status', 'diff'): text = ''
            elif request[0] == 'check-ignore': text = request[1] + '\n'
            elif request[0] == 'show': text = e.frozen(request[1].split(':', 1)[1])
            else: text = OBJECTS[request[1].split(':', 1)[1]] + '\n'
            return subprocess.CompletedProcess(args, 0, stdout=text, stderr='')
        with tempfile.TemporaryDirectory(prefix='accessor-failure-', dir=e.ROOT / '.local') as temporary:
            output = Path(temporary) / 'receipt'
            argv = ['run_accessors.py', '--lake', '/test/lake', '--rustc', '/test/rustc', '--core-tools-built-from', BUILD, '--artifacts', str(output)]
            with (
                patch.object(runner, 'run_process', side_effect=process),
                patch.object(runner, 'implementation_state', side_effect=[initial, initial, ValueError('post-failure capture failed')]),
                patch.object(runner.shutil, 'which', side_effect=lambda value: '/test/' + Path(value).name),
                patch.dict(runner.os.environ, {}, clear=True), patch('sys.argv', argv), patch('sys.stderr', io.StringIO()),
            ):
                self.assertEqual(runner.main(), 1)
            report = json.loads((output / 'report.json').read_text()); actor = report['commands'][0]
            self.assertEqual(report['status'], 'failed'); self.assertEqual(len(report['commands']), 1)
            self.assertEqual((actor['stdout'], actor['stderr']), ('partial actor stdout', 'partial actor stderr'))
            self.assertEqual(actor['outcome'], 'TimeoutExpired'); self.assertIn('capture failed', actor['protected_after_error'])
            self.assertFalse(report['source_execution'])


if __name__ == '__main__': unittest.main()
