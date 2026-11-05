"""Synthetic joint G/E/K receipts; never a behavior or accounting pass."""
from copy import deepcopy
from importlib import import_module
import io
import json
from pathlib import Path
import posixpath
import subprocess
import tempfile
import unittest
from unittest.mock import patch

e = import_module('surface.tests.projection-catalog.accounting.qualification')
old = import_module('surface.tests.component.test_projection_catalog_runtime')
F = e.contracts()
REVISION, BUILD = '1' * 40, '2' * 40
TOOLS = dict(python='/synthetic/python', lake='/synthetic/lake', rustc='/synthetic/rustc', target='x86_64-unknown-linux-gnu')
OBJECTS = {p: format(i + 3, '040x') for i, p in enumerate(e.DEPENDENCIES)}
RELATIVE = '.local/object-model-research/synthetic-projection-joint'


def interface(item=None):
    value = old.interface(item is not None)
    historical = next(p for p in value['procedures'] if p['name'] == 'ordering_host')
    historical.update(params=[], keyParams=[], orderParams=[], formals=[
        dict(name=name.lower(), ty=dict(kind='host-record', name=name), entry=True, ok=True, err=True, valueInput=True)
        for name in ('Order', 'Index')])
    historical['formals'].append(dict(name='result', ty=dict(kind='word'), entry=False, ok=True, err=True))
    if item and item['treatment'] == 'core':
        value['procedures'][-1]['name'] = 'run'
        value['procedures'][-1]['formals'][0]['valueInput'] = True
    return value


def transcript():
    """Artificial Core/Rust streams exercise bookkeeping, not implementations."""
    protected = e.protection(F, RELATIVE)
    data = dict(format='projection-catalog-joint-qualification-1', status=e.PASSED, coverage=deepcopy(e.COUNTS), limits=e.LIMITS,
        contracts=F, source_revision=REVISION, core_tools_built_from=BUILD, source_objects=deepcopy(OBJECTS),
        artifacts_relative=RELATIVE, tools=deepcopy(TOOLS), environment=dict(VIVE_LOOP_PROFILE=None, RUSTUP_AUTO_INSTALL='0'),
        source_execution=True, reference_execution=True, native_execution=True, artifacts_verified=True,
        source_files=e.r.source_files(F['runtime']), manual_sources=e.manual_sources(F), fixtures=e.fixtures(F, RELATIVE),
        protection=protected, protection_after=protected, commands=[], git_commands=[], artifacts=[], cleanup=[],
        recovered_bytes=0, recovered_allocated_bytes=0, remaining_outputs=[],
        freezes=[dict(path=p, revision=rev) for p, rev in e.FREEZES.items()],
        initializers_before=[dict(path=p, present=False) for p in e.INITIALIZERS])
    data['initializers_after'] = deepcopy(data['initializers_before'])
    fixtures = {row['id']: row for row in data['fixtures']}; manuals = {row['id']: row for row in data['manual_sources']}; artifacts = {}
    for spec in e.obligations(data, F):
        kind, item, text, answer = spec['kind'], spec.get('unit'), '', None
        if kind == 'lean': text = 'Lean (version synthetic)\n'
        elif kind == 'rust-version': text = 'rustc synthetic\nhost: ' + TOOLS['target'] + '\n'
        elif kind == 'rust-cfg': text = 'target_pointer_width="64"\ntarget_os="linux"\n'
        elif kind == 'provider':
            fixture = spec['fixture']
            answer = dict(version=1, entry=fixture['path'], sources=[[fixture['path'], fixture['text']],
                ['$VIVE_ROOT/' + e.r.c.HOST, e.r.frozen(e.r.c.HOST)]], interface=interface())
        elif kind == 'check': answer = dict(status='checked', profile='scalar-0-readonly-host', functions=3, core_admission='not-run')
        elif kind == 'api': answer = e.r.expected_api(F['runtime'])
        if item:
            if item['id'] not in artifacts:
                a = dict(id=item['id'], role=item['role'], entry=item['entry'])
                if item['treatment'] == 'core': a['core'] = manuals[item['id']]['text']
                else:
                    imported = posixpath.relpath(item['group'] + '/provider.vive', item['id'])
                    a.update(core='import ' + imported + '\n\nproc surface_export in mode:word val order:Order val index:Index tag?:word payload?:word ok = tag payload err =\n  set tag 1\n  set payload 0\n  return ok\nend\n',
                        map=dict(source='source.vive', mappings=[dict(core_line=4, line=9, column=1)]))
                artifacts[item['id']] = a; data['artifacts'].append(a)
            a = artifacts[item['id']]; fixture = fixtures[item['group']]
            if kind == 'snapshot':
                answer = dict(version=1, entry=e.core_path(item), sources=[[e.core_path(item), a['core']],
                    [fixture['path'], fixture['text']], ['$VIVE_ROOT/' + e.r.c.HOST, e.r.frozen(e.r.c.HOST)]], interface=interface(item))
                a['snapshot'] = answer
            elif kind == 'reference': answer = e.r.reference_expected(item); a.update(inputs=e.reference_inputs(item), reference=answer)
            elif kind == 'export':
                text = '// Artificial Rust text; not compiled.\n'; a.update(rust=text, observer=e.r.render_observer(item))
                keys = {'control.vive': 'core', 'generated.vive': 'core', 'source-map.json': 'map', 'inputs.json': 'inputs', 'generated.rs': 'rust', 'observer.rs': 'observer'}
                a['files'] = {name: dict(kind='regular-file', mode='0644', canonical='$RUN_ROOT/' + item['id'] + '/' + name,
                    text=json.dumps(a[keys[name]]) if name.endswith('.json') else a[keys[name]]) for name in e.filenames(item)}
            elif kind == 'native':
                answer = e.r.native_expected(spec['row'])
                if spec['retire_after']:
                    data['cleanup'].append(dict(path=spec['argv'][0], after_label=spec['label'], completed_commands=len(data['commands']) + 1,
                        active_consumers=[], removed=True, absent_after=True, recovered_bytes=0, recovered_allocated_bytes=0))
        if kind == 'admit': text = 'checked synthetic\n'
        if answer is not None: text = json.dumps(answer)
        data['commands'].append(dict(label=spec['label'], argv=spec['argv'], cwd=spec['cwd'], timeout=spec['timeout'], returncode=0,
            stdout=text, stderr='', protected_before=protected, protected_after=protected))
    data['git_commands'] = [dict(label='git-' + str(i), argv=['git', *args], cwd='$VIVE_ROOT', returncode=0, stdout=text, stderr='')
        for i, (args, text) in enumerate(e.git_obligations(data))]
    return data


def synthetic_git(*args):
    if args[:2] == ('rev-parse', '--verify') and args[2].removesuffix('^{commit}') in (REVISION, BUILD): return args[2].removesuffix('^{commit}') + '\n'
    if args == ('diff', BUILD, REVISION, '--', 'core'): return ''
    if args[0] == 'rev-parse' and args[1].startswith(REVISION + ':'): return OBJECTS[args[1].split(':', 1)[1]] + '\n'
    builder = F['runtime']['packet']['freezes']['fixture_builder']
    if args == ('rev-parse', builder['revision'] + ':' + builder['path']): return OBJECTS[builder['path']] + '\n'
    raise ValueError('unknown synthetic provenance: ' + repr(args))


class ProjectionAccountingQualification(unittest.TestCase):
    @classmethod
    def setUpClass(cls): cls.receipt = transcript()

    def validate(self, data):
        with patch.object(e.r.rt, 'git_read', side_effect=synthetic_git): return e.validate_report(data, F)

    def test_full_synthetic_receipt_has_five_variants_and_no_token_count(self):
        self.assertEqual(self.validate(self.receipt), dict(commands=585, groups=8, units=40, Reference=115, native=230, builds=80, cost='not-run'))
        specs = e.obligations(self.receipt, F)
        for kind, count in (('emit', 32), ('reference', 40), ('export', 40), ('build', 80), ('native', 230), ('api', 32)):
            self.assertEqual(sum(s['kind'] == kind for s in specs), count)
        self.assertEqual(sum(s.get('retire_after', False) for s in specs), 80)
        self.assertEqual([u['treatment'] for u in e.units(F)[:5]], ['catalog', 'catalog', 'explicit-prototypes', 'explicit-prototypes', 'core'])

    def test_ten_exact_boundary_rows_and_original13_are_separate(self):
        rows = e.boundaries(F['plan'])
        self.assertEqual([r['id'] for r in rows], ['B' + str(i).zfill(2) for i in range(1, 11)])
        self.assertEqual([r['mode'] for r in rows[:2]], [4, 2**64 - 1])
        self.assertEqual(rows[2]['expected'], dict(ok=True, words=[1, 0], fault=None))
        self.assertEqual(rows[3]['expected'], dict(ok=True, words=[0, 0], fault=None))
        self.assertEqual(rows[6]['expected'], dict(ok=True, words=[1, 4294967295], fault=None))
        self.assertEqual(rows[7]['expected'], dict(ok=True, words=[1, 1], fault=None))
        self.assertEqual(rows[8]['expected'], dict(ok=False, words=[], fault=None))
        self.assertEqual(rows[9]['expected'], dict(ok=True, words=[1, 0], fault=None))
        with self.assertRaises(ValueError): e.boundaries(F['plan'].replace('| B03 | 2 |', '| B03 | 1 |'))
        self.assertEqual(len(F['runtime']['packet']['cases']), 13)

    def test_manual_control_has_exact_body_import_and_no_source_map(self):
        a = next(a for a in self.receipt['artifacts'] if a['role'] == 'hand-authored-core')
        self.assertNotIn('map', a); self.assertNotIn('source-map.json', a['files'])
        self.assertEqual(a['entry'], 'run')
        for source in self.receipt['manual_sources']:
            self.assertEqual(source['text'], F['control'].replace(source['import_rebase']['before'], source['import_rebase']['after'], 1))
        for mode in ('map', 'body', 'entry', 'role', 'import'):
            data = deepcopy(self.receipt); a = next(a for a in data['artifacts'] if a['role'] == 'hand-authored-core')
            if mode == 'map': a['map'] = {}
            elif mode == 'body':
                a['core'] = a['core'].replace('le n 4294967295', 'le n 4294967296', 1)
                a['snapshot']['sources'][0][1] = a['core']; a['files']['control.vive']['text'] = a['core']
                next(c for c in data['commands'] if c['label'] == a['id'] + '-snapshot')['stdout'] = json.dumps(a['snapshot'])
            elif mode == 'entry': a['entry'] = e.r.rt.SYMBOL
            elif mode == 'role': a['role'] = 'emitted-source'
            else: data['manual_sources'][0]['import_rebase']['target'] = '$RUN_ROOT/other/provider.vive'
            with self.subTest(mode=mode), self.assertRaises(ValueError): self.validate(data)

    def test_index_upper_changes_only_its_selected_body_and_relative_import(self):
        fixture = self.receipt['fixtures'][-1]
        self.assertEqual(fixture['id'], 'index-upper')
        mutation = fixture['mutation']; original = e.r.frozen(e.r.c.PROVIDER)
        self.assertEqual(mutation['accessor'], 'host_index_count')
        self.assertEqual(mutation['replacement_body'], '  set result 4294967295\n  return ok\n')
        changed = original.replace(mutation['original_body'], mutation['replacement_body'], 1).replace('import ' + mutation['original_import'] + '\n', 'import ' + mutation['relative_import'] + '\n', 1)
        self.assertEqual(changed, fixture['text'])
        data = deepcopy(self.receipt); data['fixtures'][-1]['text'] += '# extra\n'
        with self.assertRaises(ValueError): self.validate(data)

    def test_full_word_modes_are_offered_and_observer_contains_no_answers(self):
        item = e.units(F)[0]; text = e.r.render_observer(item)
        self.assertIn('18446744073709551615u64', text)
        self.assertIn("fn(u64,&'call Order,&'call Index) -> Option<(u64,u64)>", text)
        changed = deepcopy(item)
        for row in changed['rows']: row['expected'] = dict(ok=True, words=[999, 999], fault='invented')
        self.assertEqual(e.r.render_observer(changed), text)
        manual = next(u for u in e.units(F) if u['treatment'] == 'core')
        self.assertTrue(all(row['procedure'] == 'run' for row in e.reference_inputs(manual)))

    def test_literal_output_payload_tag_guard_allocation_and_input_corruption_refuse(self):
        for mode in ('raw-ref', 'raw-and-summary', 'native', 'allocator', 'input-mutation', 'input-entry', 'bool-word'):
            data = deepcopy(self.receipt); a = data['artifacts'][0]
            reference = next(c for c in data['commands'] if c['label'] == a['id'] + '-reference')
            native = next(c for c in data['commands'] if c['label'] == a['id'] + '-O0-B01')
            if mode in ('raw-ref', 'raw-and-summary', 'bool-word'):
                value = json.loads(reference['stdout']); value[0]['words'] = [True, 0] if mode == 'bool-word' else [0, 0]
                reference['stdout'] = json.dumps(value)
                if mode == 'raw-and-summary': a['reference'] = value
            elif mode == 'input-entry': a['inputs'][0]['procedure'] = 'run'
            else:
                value = json.loads(native['stdout'])
                if mode == 'native': value.update(ok=True, words=[1, 0])
                elif mode == 'allocator': value['allocations']['alloc'] = 1
                else: value['unchanged_input'] = False
                native['stdout'] = json.dumps(value)
            with self.subTest(mode=mode), self.assertRaises(ValueError): self.validate(data)

    def test_missing_actors_manual_masks_guard_pins_and_cleanup_refuse(self):
        for mode in ('omit', 'duplicate', 'status', 'stream', 'timeout', 'ABI', 'output-val', 'metadata', 'historical-mask', 'core-pin', 'dependency', 'git', 'retire', 'symlink', 'cleanup-error'):
            data = deepcopy(self.receipt)
            a = next(a for a in data['artifacts'] if a['role'] == 'hand-authored-core')
            if mode == 'omit': data['commands'].pop()
            elif mode == 'duplicate': data['commands'].append(data['commands'][0])
            elif mode == 'status': data['commands'][0]['returncode'] = 1
            elif mode == 'stream': data['commands'][0]['stdout'] = None
            elif mode == 'timeout': data['commands'][0]['timeout'] = 0
            elif mode in ('ABI', 'output-val', 'metadata', 'historical-mask'):
                interface = a['snapshot']['interface']; entry = next(p for p in interface['procedures'] if p['name'] == 'run')
                if mode == 'ABI': entry['formals'][1]['ty']['name'] = 'Index'
                elif mode == 'output-val': entry['formals'][-1]['valueInput'] = 0
                elif mode == 'metadata': interface['nominals'][0]['hostView'] = 1
                else: next(p for p in interface['procedures'] if p['name'] == 'ordering_host')['formals'][-1]['err'] = False
                next(c for c in data['commands'] if c['label'] == a['id'] + '-snapshot')['stdout'] = json.dumps(a['snapshot'])
            elif mode == 'core-pin': data['core_tools_built_from'] = 'main'
            elif mode == 'dependency': data['source_objects'][e.CONTROL] = 'f' * 40
            elif mode == 'git': data['git_commands'][0]['argv'] = ['git', '--version']
            elif mode == 'retire': data['cleanup'][0]['completed_commands'] -= 1
            elif mode == 'cleanup-error': data['cleanup_errors'] = ['unresolved cleanup failure']
            else: a['files']['control.vive']['kind'] = 'symlink'
            with self.subTest(mode=mode), self.assertRaises(ValueError): self.validate(data)

    def test_failed_first_actor_retains_streams_and_manual_protection_without_real_execution(self):
        calls = []
        def process(argv, **kwargs):
            calls.append(argv)
            if argv[0] != 'git': raise subprocess.TimeoutExpired(argv, 30, output=b'partial out\n', stderr=b'partial err\n')
            args = argv[1:]
            if args == ['rev-parse', 'HEAD']: text = REVISION + '\n'
            elif args[:2] == ['rev-parse', '--verify']: text = BUILD + '\n'
            elif args[0] in ('status', 'diff'): text = ''
            elif args[0] == 'check-ignore': text = args[1] + '\n'
            elif args[0] == 'rev-parse': text = OBJECTS[args[1].split(':', 1)[1]] + '\n'
            elif args[0] == 'show': text = e.frozen(args[1].split(':', 1)[1])
            else: raise ValueError('unexpected synthetic command')
            return subprocess.CompletedProcess(argv, 0, text, '')
        parent = e.ROOT / '.local/object-model-research'; parent.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(prefix='projection-joint-synthetic-', dir=parent) as directory:
            out = Path(directory) / 'out'
            with patch.object(e, 'run_process', side_effect=process), patch.object(e.shutil, 'which', side_effect=lambda value: value), \
                 patch.dict(e.os.environ, {}, clear=True), patch('sys.stderr', io.StringIO()), patch('sys.stdout', io.StringIO()):
                result = e.main(['--artifacts', str(out), '--lake', TOOLS['lake'], '--rustc', TOOLS['rustc'], '--core-tools-built-from', BUILD])
            self.assertEqual(result, 1); data = e.decode((out / 'report.json').read_text())
            self.assertEqual(data['status'], 'failed'); self.assertIn('TimeoutExpired', data['error'])
            self.assertEqual(data['commands'][0]['stdout'], 'partial out\n'); self.assertEqual(data['commands'][0]['stderr'], 'partial err\n')
            self.assertEqual(len([c for c in calls if c[0] != 'git']), 1)
            self.assertEqual(len(data['manual_sources']), 8)
            state, sealed, torn = e.journal_api.recover_journal(out / 'report.journal.jsonl')
            self.assertTrue(sealed); self.assertFalse(torn); self.assertEqual(state, data)
            self.assertFalse(data['native_execution']); self.assertEqual(data['remaining_outputs'], [])
            with self.assertRaises(ValueError): self.validate(data)

    def test_real_orchestration_validates_three_mocked_identities_before_actor4_failure(self):
        calls = []
        def process(argv, **kwargs):
            calls.append(argv)
            if argv[0] == 'git':
                args = argv[1:]
                if args == ['rev-parse', 'HEAD']: text = REVISION + '\n'
                elif args[:2] == ['rev-parse', '--verify']: text = BUILD + '\n'
                elif args[0] in ('status', 'diff'): text = ''
                elif args[0] == 'check-ignore': text = args[1] + '\n'
                elif args[0] == 'rev-parse': text = OBJECTS[args[1].split(':', 1)[1]] + '\n'
                elif args[0] == 'show': text = e.frozen(args[1].split(':', 1)[1])
                else: raise ValueError('unexpected synthetic Git command')
            elif argv[1:] == ['env', 'lean', '--version']: text = 'Lean (version synthetic)\n'
            elif argv[1:] == ['-vV']: text = 'rustc synthetic\nhost: ' + TOOLS['target'] + '\n'
            elif argv[1:] == ['--print', 'cfg', '--target', TOOLS['target']]: text = 'target_pointer_width="64"\ntarget_os="linux"\n'
            else: raise subprocess.TimeoutExpired(argv, 180, output=b'Core admission prefix\n', stderr=b'admission interruption\n')
            return subprocess.CompletedProcess(argv, 0, text, '')
        parent = e.ROOT / '.local/object-model-research'
        with tempfile.TemporaryDirectory(prefix='projection-identities-synthetic-', dir=parent) as directory:
            out = Path(directory) / 'out'
            with patch.object(e, 'run_process', side_effect=process), patch.object(e.shutil, 'which', side_effect=lambda value: value), \
                 patch.dict(e.os.environ, {}, clear=True), patch('sys.stderr', io.StringIO()), patch('sys.stdout', io.StringIO()):
                result = e.main(['--artifacts', str(out), '--lake', TOOLS['lake'], '--rustc', TOOLS['rustc'], '--core-tools-built-from', BUILD])
            self.assertEqual(result, 1); data = e.decode((out / 'report.json').read_text())
            self.assertIn('TimeoutExpired', data['error'])
            self.assertEqual([row['label'] for row in data['commands']], ['lean-version', 'rustc-version', 'rustc-target-cfg', 'original-provider-admit-before'])
            self.assertEqual([row['timeout'] for row in data['commands']], [30, 30, 30, 180])
            self.assertTrue(all(row['returncode'] == 0 and 'outcome' not in row for row in data['commands'][:3]))
            self.assertEqual(data['tools']['target'], TOOLS['target'])
            self.assertEqual(data['commands'][3]['stdout'], 'Core admission prefix\n')
            self.assertEqual(data['commands'][3]['stderr'], 'admission interruption\n')
            self.assertEqual(len([argv for argv in calls if argv[0] != 'git']), 4)
            self.assertFalse(data['reference_execution']); self.assertFalse(data['native_execution'])
            self.assertEqual(data['cleanup'], [])

    def test_malformed_cli_build_pin_refuses_before_directory_or_actor(self):
        parent = e.ROOT / '.local/object-model-research'
        with tempfile.TemporaryDirectory(prefix='projection-pin-synthetic-', dir=parent) as directory:
            out = Path(directory) / 'out'
            with patch.object(e, 'run_process') as process, self.assertRaises(ValueError):
                e.main(['--artifacts', str(out), '--lake', TOOLS['lake'], '--core-tools-built-from', 'short-pin'])
            process.assert_not_called(); self.assertFalse(out.exists())


if __name__ == '__main__': unittest.main()
