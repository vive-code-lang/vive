"""Synthetic controlled-provider receipts, not Source/native qualification."""
from copy import deepcopy
from importlib import import_module
import io
import json
from pathlib import Path
import posixpath
import re
import subprocess
import tempfile
import unittest
from unittest.mock import patch

e = import_module('surface.tests.host-ordering.algorithm.controlled_evidence')
runner = import_module('surface.tests.host-ordering.algorithm.run_controlled')
provider_fixture = import_module('surface.tests.component.test_host_algorithm_receiver')
PLAN, OLD, BEHAVIOR = e.contracts()
REVISION, BUILD = '1' * 40, '2' * 40
TOOLS = dict(python='/test/python', lake='/test/lake', rustc='/test/rustc', target='x86_64-unknown-linux-gnu')
OBJECTS = {name: format(index + 3, '040x') for index, name in enumerate(e.DEPENDENCIES)}
RELATIVE = '.local/synthetic-controlled-histories'


def interface(item=None):
    result = provider_fixture.interface()
    if item is not None:
        formals = [dict(name=name, ty={'kind': 'host-record', 'name': kind}, entry=True, ok=True, err=True,
                        valueInput=True, loanFrom=None) for name, kind in zip(item['input_names'], item['input_records'])]
        formals += [dict(name=name, ty={'kind': 'word'}, entry=False, ok=True, err=False, loanFrom=None) for name in ('tag', 'payload')]
        result['procedures'].append(dict(name='surface_export', params=[], keyParams=[], orderParams=[], formals=formals))
    return result


def transcript():
    """Artificial command records exercise bookkeeping and literal corruption."""
    fixtures = [e.provider_fixture(row, RELATIVE) for row in e.histories(PLAN).values()]
    indexed = {fixture['id']: fixture for fixture in fixtures}
    protected = {path: dict(kind='regular-file', canonical='$VIVE_ROOT/' + path, mode='0644', text=e.frozen(path))
                 for path in (e.SOURCE, e.WRAPPERS, e.PROVIDER, e.HOST)}
    protected.update({fixture['path']: dict(kind='regular-file', canonical=fixture['path'], mode='0644', text=fixture['text']) for fixture in fixtures})
    data = dict(status=e.PASSED, source_revision=REVISION, core_tools_built_from=BUILD, source_objects=deepcopy(OBJECTS),
                artifacts_relative=RELATIVE, coverage=deepcopy(e.COUNTS), environment=dict(VIVE_LOOP_PROFILE=None, RUSTUP_AUTO_INSTALL='0'),
                source_execution=True, reference_execution=True, native_execution=True, artifacts_verified=True,
                separate_cohorts=deepcopy(e.SEPARATE), contracts=dict(plan=PLAN, source_plan=OLD, behavior=BEHAVIOR),
                protection=protected, fixtures=fixtures, freezes=[dict(path=path, revision=revision) for path, revision in e.FREEZES.items()],
                tools=TOOLS, commands=[], git_commands=[], artifacts=[], cleanup=[], recovered_allocated_bytes=0,
                initializers_before=[dict(path=path, present=False) for path in e.INITIALIZERS])
    data['initializers_after'] = deepcopy(data['initializers_before']); artifacts = {}
    for spec in e.obligations(data, PLAN, OLD, BEHAVIOR):
        kind = spec['kind']; text = ''; answer = None; item = spec.get('unit'); history = spec.get('history')
        fixture = indexed[history['id']] if history else None
        if kind == 'lean': text = 'Lean (version synthetic)\n'
        elif kind == 'rust-version': text = 'rustc synthetic\nhost: ' + TOOLS['target'] + '\n'
        elif kind == 'rust-cfg': text = 'target_pointer_width="64"\n'
        elif kind == 'admit': text = 'checked synthetic\n'
        elif kind == 'provider': answer = dict(version=1, entry=fixture['path'], sources=[[fixture['path'], fixture['text']], ['$VIVE_ROOT/' + e.HOST, e.frozen(e.HOST)]], interface=interface())
        elif kind == 'check': answer = dict(status='checked', profile='scalar-0-readonly-host', functions=12 if history['cohort'] == 'count_wrapper' else 7, core_admission='not-run')
        elif kind == 'api': answer = e.expected_api(history, PLAN, OLD)
        else:
            if kind == 'emit':
                artifact = dict(id=item['id'], core='proc surface_export in value?:word ok = value err =\n  set value 0\n  return ok\nend\n',
                    map=dict(source=Path(e.source_path(history)).name, mappings=[dict(core_line=2, line=17, column=1)]))
                artifacts[item['id']] = artifact; data['artifacts'].append(artifact)
            else: artifact = artifacts[item['id']]
            if kind == 'snapshot':
                entry = '$RUN_ROOT/' + item['id'] + '/generated.vive'
                answer = dict(version=1, entry=entry, sources=[[entry, artifact['core']], [fixture['path'], fixture['text']], ['$VIVE_ROOT/' + e.HOST, e.frozen(e.HOST)]], interface=interface(item))
                artifact['snapshot'] = answer
            elif kind == 'reference':
                answer = e.reference_expected(item, PLAN); artifact.update(inputs=e.reference_inputs(item), reference=answer)
            elif kind == 'export': text = '// Artificial Rust: not compiled.\n'; artifact.update(rust=text, observer=e.render_observer(item))
            elif kind == 'native': answer = e.native_expected(history, PLAN)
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
    raise ValueError('unknown synthetic controlled Git evidence')


class HostControlledReceiver(unittest.TestCase):
    @classmethod
    def setUpClass(cls): cls.receipt = transcript()

    def validate(self, data):
        with patch.object(e.rt, 'git_read', side_effect=synthetic_git): return e.validate_report(data, PLAN, OLD, BEHAVIOR)

    def test_complete_synthetic_receipt_is_separate_and_serial(self):
        self.assertEqual(self.validate(self.receipt), dict(histories=14, constant_histories=8, ordinary_errors=6,
            styles=2, Reference=28, native=56, builds=56, commands=339, separate_cohorts='unrun'))
        self.assertEqual(len(self.receipt['fixtures']), 14)
        self.assertEqual(len(self.receipt['artifacts']), 28)

    def test_fixture_changes_one_body_one_import_and_no_other_procedure(self):
        original = e.frozen(e.PROVIDER)
        pieces = {match.group(1): match.group(0) for match in re.finditer(r'^proc (\w+) in [^\n]+\n.*?^end\n', original, re.M | re.S)}
        for row in PLAN['histories']:
            fixture = e.provider_fixture(row, RELATIVE); changed = fixture['text']
            for name, body in pieces.items():
                if name != row['accessor']: self.assertIn(body, changed)
            self.assertEqual(re.findall(r'^proc [^\n]+', changed, re.M), re.findall(r'^proc [^\n]+', original, re.M))
            target = fixture['mutation']['relative_import']
            self.assertEqual(posixpath.normpath(posixpath.join(RELATIVE, row['id'], target)), e.HOST)
            self.assertEqual(changed.count('import '), 1)

    def test_upper_bound_uses_only_count_wrapper_and_one_root(self):
        item = e.units(PLAN, BEHAVIOR)[0]
        self.assertEqual(item['entry'], 'read_order_count'); self.assertEqual(item['input_records'], ['Order'])
        self.assertEqual(e.reference_inputs(item)[0]['inputs'], [e.rt.transport.host_order({'conditions': []})])
        self.assertEqual(e.reference_expected(item, PLAN)[0]['words'], [1, 4294967295])
        self.assertEqual(e.expected_api(PLAN['histories'][0], PLAN, OLD)['domains'], {'Count': [0, 4294967295]})
        self.assertNotIn('4294967295', e.render_observer(item))

    def test_short_circuit_trap_and_ordinary_error_literals_are_distinct(self):
        answers = {item['history']: e.reference_expected(item, PLAN)[0] for item in e.units(PLAN, BEHAVIOR)}
        for name in ('count-overflow', 'queried-index-overflow', 'queried-path-overflow', 'invalid-bit'):
            self.assertEqual((answers[name]['ok'], answers[name]['words'], answers[name]['fault']), (False, [], None))
        for name in ('empty-skips-index-overflow', 'nested-skips-name-read', 'name-mismatch-skips-direction'):
            self.assertEqual((answers[name]['ok'], answers[name]['words']), (True, [1, 0]))
        for name in e.base.SIGNATURES:
            self.assertEqual((answers['ordinary-error-' + name]['ok'], answers['ordinary-error-' + name]['words']), (True, [0, 0]))
        changed = deepcopy(PLAN); changed['histories'][0]['public']['words'][0] = True
        with self.assertRaises(ValueError): e.histories(changed)

    def test_fixture_record_and_raw_snapshot_cannot_jointly_change_other_body(self):
        for kind in ('record', 'header', 'body', 'import', 'closure'):
            data = deepcopy(self.receipt)
            if kind == 'record': data['fixtures'][0]['mutation']['accessor'] = 'host_index_count'
            else:
                row = next(c for c in data['commands'] if c['label'] == 'count-upper-bound-provider-before'); answer = json.loads(row['stdout'])
                if kind == 'header': answer['sources'][0][1] = answer['sources'][0][1].replace('val order:Order', 'order:Order', 1)
                elif kind == 'body': answer['sources'][0][1] = answer['sources'][0][1].replace('len result fields', 'set result 9')
                elif kind == 'import': answer['sources'][0][1] = answer['sources'][0][1].replace(e.HOST, 'other.vive')
                else: answer['sources'].reverse()
                row['stdout'] = json.dumps(answer)
            with self.subTest(kind=kind), self.assertRaises(ValueError): self.validate(data)

    def test_selected_api_and_checked_provider_masks_remain_exact(self):
        for kind in ('api', 'val', 'error-word', 'marker'):
            data = deepcopy(self.receipt)
            label = 'count-upper-bound-source-api' if kind == 'api' else 'count-upper-bound-provider-before'
            row = next(c for c in data['commands'] if c['label'] == label); answer = json.loads(row['stdout'])
            if kind == 'api': answer['hosts'] = deepcopy(OLD['host_schema'])
            elif kind == 'marker': answer['interface']['nominals'][0]['hostView'] = 1
            else:
                procedure = next(p for p in answer['interface']['procedures'] if p['name'] == 'host_order_count')
                if kind == 'val': procedure['formals'][0]['valueInput'] = False
                else: procedure['formals'][-1]['err'] = True
            row['stdout'] = json.dumps(answer)
            with self.subTest(kind=kind), self.assertRaises(ValueError): self.validate(data)

    def test_correlated_wrong_answers_do_not_replace_prior_public_literals(self):
        for kind in ('reference', 'native'):
            data = deepcopy(self.receipt)
            label = 'ordinary-error-host_order_count-inline-reference' if kind == 'reference' else 'ordinary-error-host_order_count-inline-O0-ordinary-error-host_order_count'
            row = next(c for c in data['commands'] if c['label'] == label); answer = json.loads(row['stdout'])
            if kind == 'reference':
                answer[0]['words'] = [1, 0]; next(a for a in data['artifacts'] if a['id'] == 'ordinary-error-host_order_count-inline')['reference'] = answer
            else: answer['words'] = [1, 0]
            row['stdout'] = json.dumps(answer)
            with self.subTest(kind=kind), self.assertRaises(ValueError): self.validate(data)

    def test_missing_duplicate_failed_or_misrouted_actors_refuse(self):
        for kind in ('missing', 'duplicate', 'status', 'streams', 'argv', 'cwd'):
            data = deepcopy(self.receipt)
            if kind == 'missing': data['commands'].pop()
            elif kind == 'duplicate': data['commands'].append(deepcopy(data['commands'][0]))
            elif kind == 'status': data['commands'][-1]['returncode'] = 1
            elif kind == 'streams': data['commands'][-1]['stdout'] = None
            elif kind == 'argv': data['commands'][-1]['argv'][-1] = '$RUN_ROOT/unselected.vive'
            else: data['commands'][-1]['cwd'] = '$RUN_ROOT'
            with self.subTest(kind=kind), self.assertRaises(ValueError): self.validate(data)

    def test_artifact_tapes_observers_source_and_protection_are_bound(self):
        for kind in ('core', 'tape', 'observer', 'source', 'mode'):
            data = deepcopy(self.receipt)
            if kind == 'core': data['artifacts'][0]['core'] += '# changed\n'
            elif kind == 'tape': data['artifacts'][0]['inputs'][0]['procedure'] = 'ordering_host'
            elif kind == 'observer': data['artifacts'][0]['observer'] += '// changed\n'
            elif kind == 'source': data['protection'][e.SOURCE]['text'] += '// changed\n'
            else: data['commands'][-1]['protected_after'][data['fixtures'][0]['path']]['mode'] = '0600'
            with self.subTest(kind=kind), self.assertRaises(ValueError): self.validate(data)

    def test_incomplete_pins_guards_cleanup_and_scope_cannot_qualify(self):
        for kind in ('running', 'failed', 'pin', 'guard', 'cleanup', 'counter', 'cohort', 'verified'):
            data = deepcopy(self.receipt)
            if kind in ('running', 'failed'): data['status'] = kind
            elif kind == 'pin': data['core_tools_built_from'] = 'HEAD'
            elif kind == 'guard': data['git_commands'][3]['argv'][-1] = 'surface/tests/host-ordering'
            elif kind == 'cleanup': data['cleanup'][0]['active_consumers'] = [123]
            elif kind == 'counter': data['coverage']['native_observations'] = 55
            elif kind == 'cohort': data['separate_cohorts']['misuse'] = 'passed'
            else: data['artifacts_verified'] = False
            with self.subTest(kind=kind), self.assertRaises(ValueError): self.validate(data)
        with self.assertRaises(ValueError): e.decode('{"status":"failed","status":"passed"}')

    def test_equal_content_symlink_fixture_substitution_refuses(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary); original = root / 'original'; link = root / 'link'
            original.write_text('same bytes'); link.symlink_to(original.name)
            self.assertEqual(runner.read_regular(original), 'same bytes')
            with self.assertRaises(ValueError): runner.read_regular(link)

    def test_failure_keeps_streams_when_protection_recapture_also_fails(self):
        initial = self.receipt['protection']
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
        with tempfile.TemporaryDirectory(prefix='controlled-failure-', dir=e.ROOT / '.local') as temporary:
            output = Path(temporary) / 'receipt'
            argv = ['run_controlled.py', '--lake', '/test/lake', '--rustc', '/test/rustc', '--core-tools-built-from', BUILD, '--artifacts', str(output)]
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
