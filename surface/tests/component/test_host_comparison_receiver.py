"""Synthetic Core A receipt controls; no compiler, Reference or Rust execution."""
from copy import deepcopy
from importlib import import_module
import io
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

e = import_module('surface.tests.host-ordering.algorithm.comparison_evidence')
runner = import_module('surface.tests.host-ordering.algorithm.run_comparison')
provider_helper = import_module('surface.tests.component.test_host_algorithm_receiver')
PLAN, CONTROLLED, OLD, BEHAVIOR = e.contracts()
BLOBS = {p: e.frozen(p) for p in e.FREEZES}
# Helpers use their own fixed Git readers; warm their immutable blobs before
# substituting the synthetic execution revision during validator tests.
for path in e.c.FREEZES: e.c.frozen(path)
REVISION, BUILD = '1' * 40, '2' * 40
OBJECTS = {p: format(i + 3, '040x') for i, p in enumerate(e.DEPENDENCIES)}
TOOLS = dict(lake='/test/lake', rustc='/test/rustc', target='x86_64-unknown-linux-gnu')


def interface(control=False):
    value = provider_helper.interface()
    if control:
        for name, roots in [('core_ordering', [('order', 'Order'), ('index', 'Index')]), ('core_order_count', [('order', 'Order')])]:
            formals = [dict(name=n, ty={'kind': 'host-record', 'name': ty}, entry=True, ok=True, err=True,
                valueInput=True, loanFrom=None) for n, ty in roots]
            formals += [dict(name=n, ty={'kind': 'word'}, entry=False, ok=True, err=False, loanFrom=None) for n in ['tag', 'payload']]
            value['procedures'].append(dict(name=name, params=[], keyParams=[], orderParams=[], formals=formals))
    return value


def transcript(relative='.local/synthetic-Core-A', *, native=False):
    items = e.units(CONTROLLED, BEHAVIOR); fixtures = [e.fixture(u, CONTROLLED, relative) for u in items]
    providers = {f['id']: f for f in fixtures}
    protected = {p: dict(kind='regular-file', canonical='$VIVE_ROOT/' + p, mode='0644', text=BLOBS[p]) for p in e.ORIGINALS}
    artifacts = {}
    for item in items:
        f = providers[item['id']]
        protected[f['path']] = dict(kind='regular-file', canonical=f['path'], mode='0644', text=f['text'])
        path = e.control_path(item); protected[path] = dict(kind='regular-file', canonical=path, mode='0644', text=BLOBS[e.CONTROL])
        artifacts[item['id']] = dict(id=item['id'], core=BLOBS[e.CONTROL], inputs=e.reference_inputs(item), observer=e.render_observer(item))
    data = dict(status=e.PASSED, source_revision=REVISION, core_tools_built_from=BUILD, source_objects=deepcopy(OBJECTS),
        artifacts_relative=relative, coverage=deepcopy(e.COUNTS), environment=dict(VIVE_LOOP_PROFILE=None, RUSTUP_AUTO_INSTALL='0'),
        source_compilation=False, source_execution=False, reference_execution=True, native_execution=True, artifacts_verified=True,
        contracts=dict(plan=PLAN, controlled=CONTROLLED, source_plan=OLD, behavior=BEHAVIOR), fixtures=fixtures,
        protection=protected, artifacts=list(artifacts.values()), commands=[], git_commands=[], cleanup=[], recovered_allocated_bytes=0,
        tools=deepcopy(TOOLS), freezes=[dict(path=p, revision=r) for p, r in e.FREEZES.items()],
        initializers_before=[dict(path=p, present=False) for p in e.INITIALIZERS], initializers_after=[dict(path=p, present=False) for p in e.INITIALIZERS])
    if native: data["native_backend"] = "c"
    for spec in e.obligations(data, CONTROLLED, BEHAVIOR):
        kind = spec['kind']; item = spec.get('unit'); answer = None; text = ''
        if kind == 'lean': text = 'Lean (version synthetic)\n'
        elif kind == 'rust-version': text = 'rustc synthetic\nhost: ' + TOOLS['target'] + '\n'
        elif kind == 'rust-cfg': text = 'target_pointer_width="64"\n'
        elif kind == 'admit': text = 'checked synthetic\n'
        else:
            artifact = artifacts[item['id']]; provider = providers[item['id']]
            if kind in ('provider', 'snapshot'):
                entry = provider['path']; sources = [[entry, provider['text']], ['$VIVE_ROOT/' + e.HOST, BLOBS[e.HOST]]]
                if kind == 'snapshot': entry = e.control_path(item); sources = [[entry, BLOBS[e.CONTROL]], *sources]
                answer = dict(version=1, entry=entry, sources=sources, interface=interface(kind == 'snapshot'))
                if kind == 'snapshot': artifact['snapshot'] = answer
            elif kind == 'reference': answer = e.reference_expected(item, CONTROLLED, BEHAVIOR); artifact['reference'] = answer
            elif kind == 'export': text = '// Synthetic Rust, not compiled.\n'; artifact['rust'] = text
            elif kind == 'native': answer = e.native_expected(item, spec['row'], CONTROLLED, BEHAVIOR)
            elif kind == 'build': data['cleanup'].append(dict(path=spec['argv'][-1], active_consumers=[], removed=True, recovered_allocated_bytes=0))
        if answer is not None: text = json.dumps(answer)
        data['commands'].append(dict(label=spec['label'], argv=spec['argv'], cwd=spec['cwd'], returncode=0, stdout=text, stderr='',
            protected_before=deepcopy(protected), protected_after=deepcopy(protected)))
    for i, (argv, stdout) in enumerate(e.git_obligations(data)):
        data['git_commands'].append(dict(label='git-' + str(i), argv=['git', *argv], cwd='$VIVE_ROOT', returncode=0, stdout=stdout, stderr=''))
    return data


def synthetic_git(*argv):
    if argv == ('rev-parse', 'HEAD'): return REVISION + '\n'
    if argv[:2] == ('rev-parse', '--verify'):
        revision = argv[2].removesuffix('^{commit}')
        if revision in (REVISION, BUILD): return revision + '\n'
    if argv == ('diff', BUILD, REVISION, '--', 'core'): return ''
    if argv == ('status', '--porcelain', '--', *e.DEPENDENCIES, *e.INITIALIZERS): return ''
    if argv[0] == 'check-ignore': return argv[1] + '\n'
    if argv[0] == 'rev-parse' and argv[1].startswith(REVISION + ':'): return OBJECTS[argv[1].split(':', 1)[1]] + '\n'
    if argv[0] == 'show':
        revision, path = argv[1].split(':', 1)
        if revision == e.FREEZES[path]: return BLOBS[path]
    raise ValueError('unknown synthetic Core A Git request: ' + repr(argv))


class HostComparisonReceiver(unittest.TestCase):
    @classmethod
    def setUpClass(cls): cls.receipt = transcript()

    def validate(self, data):
        with patch.object(e.rt, 'git_read', side_effect=synthetic_git): return e.validate_report(data, PLAN, CONTROLLED, OLD, BEHAVIOR)

    def test_complete_synthetic_receipt_has_only_authored_Core_behavior(self):
        self.assertEqual(self.validate(self.receipt), e.COUNTS)
        self.assertEqual(len(self.receipt['commands']), 253)
        self.assertFalse(self.receipt['source_compilation']); self.assertFalse(self.receipt['source_execution'])
        self.assertEqual(sum(len(a['reference']) for a in self.receipt['artifacts']), 50)
        self.assertEqual(len(self.receipt['cleanup']), 30)

    def test_upper_bound_selects_wrapper_and_one_root_without_huge_loop(self):
        item = e.units(CONTROLLED, BEHAVIOR)[1]
        self.assertEqual(item['id'], 'count-upper-bound'); self.assertEqual(item['entry'], 'core_order_count')
        self.assertEqual(item['input_records'], ['Order']); self.assertEqual(item['rows'][0]['order'], {'conditions': []})
        self.assertEqual(e.reference_expected(item, CONTROLLED, BEHAVIOR)[0]['words'], [1, 4294967295])
        self.assertEqual(e.reference_inputs(item)[0]['procedure'], 'core_order_count')
        self.assertNotIn('4294967295', e.render_observer(item))
        self.assertTrue(all(u['entry'] == 'core_ordering' for u in e.units(CONTROLLED, BEHAVIOR)[2:]))

    def test_literals_preserve_error0_trap_and_ordinary_success0(self):
        units = e.units(CONTROLLED, BEHAVIOR)
        original = {r['id']: r for r in e.reference_expected(units[0], CONTROLLED, BEHAVIOR)}
        self.assertEqual(original['empty-both']['words'], [1, 0]); self.assertEqual(original['one-ascending-forward']['words'], [1, 1])
        replies = {u['id']: e.reference_expected(u, CONTROLLED, BEHAVIOR)[0] for u in units[1:]}
        self.assertEqual((replies['count-overflow']['ok'], replies['count-overflow']['words']), (False, []))
        self.assertEqual(replies['ordinary-error-host_order_count']['words'], [0, 0])

    def test_control_and_provider_fixtures_are_exactly_frozen(self):
        for field in ('core', 'provider', 'mutation', 'import', 'closure'):
            data = deepcopy(self.receipt)
            if field == 'core': data['artifacts'][0]['core'] += '\n'
            elif field == 'provider': data['fixtures'][0]['text'] = data['fixtures'][0]['text'].replace('len result conditions', 'set result 0')
            elif field == 'mutation': data['fixtures'][1]['mutation']['accessor'] = 'host_index_count'
            elif field == 'import': data['fixtures'][0]['target'] = '$RUN_ROOT/other.vive'
            else:
                row = next(r for r in data['commands'] if r['label'] == 'original-snapshot'); value = json.loads(row['stdout'])
                value['sources'].reverse(); row['stdout'] = json.dumps(value); data['artifacts'][0]['snapshot'] = value
            with self.subTest(field=field), self.assertRaises(ValueError): self.validate(data)

    def test_both_authored_entry_headers_and_complete_schemas_are_checked(self):
        for kind in ('entry-name', 'root-order', 'val', 'output-err', 'loan', 'generic', 'schema', 'extra-proc'):
            data = deepcopy(self.receipt); row = next(r for r in data['commands'] if r['label'] == 'original-snapshot')
            value = json.loads(row['stdout']); interface = value['interface']; proc = interface['procedures'][-2]
            if kind == 'entry-name': interface['procedures'][-1]['name'] = 'wrong_wrapper'
            elif kind == 'root-order': proc['formals'][:2] = proc['formals'][:2][::-1]
            elif kind == 'val': proc['formals'][0]['valueInput'] = False
            elif kind == 'output-err': proc['formals'][-1]['err'] = True
            elif kind == 'loan': proc['formals'][-1]['loanFrom'] = 0
            elif kind == 'generic': proc['params'] = ['T']
            elif kind == 'schema': interface['nominals'].pop()
            else: interface['procedures'].append(dict(name='extra'))
            row['stdout'] = json.dumps(value); data['artifacts'][0]['snapshot'] = value
            with self.subTest(kind=kind), self.assertRaises(ValueError): self.validate(data)

    def test_reference_and_native_cannot_share_a_recalibrated_answer(self):
        for kind in ('reference', 'native', 'bool', 'allocation', 'unchanged'):
            data = deepcopy(self.receipt); label = 'original-reference' if kind == 'reference' else 'original-O0-empty-both'
            row = next(r for r in data['commands'] if r['label'] == label); value = json.loads(row['stdout'])
            if kind == 'reference': value[0]['words'] = [0, 0]; data['artifacts'][0]['reference'] = value
            elif kind == 'native': value['words'] = [0, 0]
            elif kind == 'bool': value['ok'] = 1
            elif kind == 'allocation': value['allocations']['alloc'] = 1
            else: value['unchanged_input'] = False
            row['stdout'] = json.dumps(value)
            with self.subTest(kind=kind), self.assertRaises(ValueError): self.validate(data)

    def test_missing_refused_reordered_or_misrouted_actors_fail(self):
        for kind in ('missing', 'duplicate', 'refused', 'order', 'entry', 'cwd', 'bool-exit', 'streams'):
            data = deepcopy(self.receipt); index = next(i for i,r in enumerate(data['commands']) if r['label'] == 'original-admit')
            if kind == 'missing': data['commands'].pop(index)
            elif kind == 'duplicate': data['commands'].append(deepcopy(data['commands'][index]))
            elif kind == 'refused': data['commands'][index].update(returncode=65, stdout='', stderr='Core refused')
            elif kind == 'order': data['commands'][index:index+2] = data['commands'][index:index+2][::-1]
            elif kind == 'entry': next(r for r in data['commands'] if r['label'] == 'original-export')['argv'][-1] = 'ordering_host'
            elif kind == 'cwd': data['commands'][index]['cwd'] = '$RUN_ROOT'
            elif kind == 'bool-exit': data['commands'][index]['returncode'] = False
            else: data['commands'][index].pop('stderr')
            with self.subTest(kind=kind), self.assertRaises(ValueError): self.validate(data)

    def test_tape_observer_bytes_and_source_mode_are_bound(self):
        for kind in ('procedure', 'root', 'observer', 'rust', 'mode'):
            data = deepcopy(self.receipt)
            if kind == 'procedure': data['artifacts'][1]['inputs'][0]['procedure'] = 'core_ordering'
            elif kind == 'root': data['artifacts'][0]['inputs'][0]['inputs'].reverse()
            elif kind == 'observer': data['artifacts'][0]['observer'] += '// changed\n'
            elif kind == 'rust': data['artifacts'][0]['rust'] += '// different raw\n'
            else: data['commands'][-1]['protected_after'][e.CONTROL]['mode'] = '0600'
            with self.subTest(kind=kind), self.assertRaises(ValueError): self.validate(data)

    def test_incomplete_guard_environment_scope_and_cleanup_fail(self):
        actions = [lambda d:d['git_commands'].pop(), lambda d:d['source_objects'].update({e.CONTROL:'f'*40}),
            lambda d:d['environment'].update(VIVE_LOOP_PROFILE='1'), lambda d:d.update(source_compilation=True),
            lambda d:d.update(artifacts_verified=1), lambda d:d['cleanup'].pop(),
            lambda d:d['cleanup'][0].update(active_consumers=[123]), lambda d:d['cleanup'][0].update(removed=False),
            lambda d:d.update(recovered_allocated_bytes=1), lambda d:d['coverage'].update(native_observations=99)]
        for action in actions:
            data = deepcopy(self.receipt); action(data)
            with self.subTest(action=action), self.assertRaises(ValueError): self.validate(data)
        with self.assertRaises(ValueError): e.decode('{"ok":true,"ok":false}')

    def test_fake_orchestration_retains_failed_streams_and_retires_owned_output(self):
        """All actors are fake; a small marker file stands in for a Rust binary."""
        with tempfile.TemporaryDirectory(dir=e.ROOT / '.local') as temporary:
            out = Path(temporary) / 'fake'; expected = transcript(out.relative_to(e.ROOT).as_posix(), native=True)
            actors = iter(expected['commands']); seen = []
            def fake_process(argv, *, cwd, timeout, **kwargs):
                if argv[0] == 'git': return subprocess.CompletedProcess(argv, 0, synthetic_git(*argv[1:]), '')
                row = next(actors); norm = lambda v:str(v).replace(str(out),'$RUN_ROOT').replace(str(e.ROOT),'$VIVE_ROOT')
                self.assertEqual(list(map(norm,argv)),row['argv']); self.assertEqual(norm(cwd),row['cwd']); seen.append(row['label'])
                if row['label'] == 'original-O0-build': Path(argv[-1]).write_bytes(b'synthetic output, never executable')
                if row['label'] == 'original-O0-empty-both':
                    raise subprocess.TimeoutExpired(argv,180,output='partial native stdout',stderr='partial native stderr')
                return subprocess.CompletedProcess(argv,0,row['stdout'],row['stderr'])
            args=['run_comparison.py','--lake','/test/lake','--rustc','/test/rustc','--core-tools-built-from',BUILD,'--artifacts',str(out)]
            with patch('sys.argv',args), patch.dict('os.environ',{},clear=True), patch.object(runner,'run_process',side_effect=fake_process), \
                 patch.object(runner.shutil,'which',side_effect=lambda p:p), patch.object(e.rt,'git_read',side_effect=synthetic_git), \
                 patch.object(runner,'active_consumers',return_value=[]), patch('sys.stderr',new=io.StringIO()):
                self.assertEqual(runner.main(),1)
            data=e.decode((out/'report.json').read_text()); self.assertEqual(data['status'],'failed')
            self.assertEqual(seen[-1],'original-O0-empty-both'); row=data['commands'][-1]
            self.assertEqual(row['outcome'],'TimeoutExpired'); self.assertEqual(row['stdout'],'partial native stdout')
            self.assertEqual(row['stderr'],'partial native stderr'); self.assertEqual(row['protected_before'],row['protected_after'])
            self.assertFalse((out/'original/O0.bin').exists()); self.assertTrue(data['cleanup'][0]['removed'])
            self.assertGreater(data['recovered_allocated_bytes'],0); self.assertTrue((out/'original/generated.rs').is_file())
            self.assertEqual(len(data['artifacts'][0]['reference']),36); self.assertEqual(data['coverage'],{k:0 for k in e.COUNTS})
            with self.assertRaises(ValueError): self.validate(data)

    def test_startup_failure_cannot_report_completion(self):
        with tempfile.TemporaryDirectory(dir=e.ROOT / '.local') as temporary:
            out=Path(temporary)/'failed'; error=FileNotFoundError('synthetic missing Git'); error.stdout='startup stdout'; error.stderr='startup stderr'
            args=['run_comparison.py','--lake','/test/lake','--core-tools-built-from',BUILD,'--artifacts',str(out)]
            with patch('sys.argv',args), patch.dict('os.environ',{},clear=True), patch.object(runner,'run_process',side_effect=error), patch('sys.stderr',new=io.StringIO()):
                self.assertEqual(runner.main(),1)
            data=e.decode((out/'report.json').read_text()); self.assertEqual(data['status'],'failed'); self.assertEqual(data['commands'],[])
            self.assertEqual(data['git_commands'][0]['stdout'],'startup stdout'); self.assertEqual(data['git_commands'][0]['stderr'],'startup stderr')


if __name__ == '__main__': unittest.main()
