"""Synthetic projection receipts and orchestration; no language/native gate."""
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

from surface.tests.fixtures.ordering import provider_interface

e = import_module('surface.tests.projection-catalog.runtime')
FROZEN = e.contracts()
REVISION, BUILD = '1' * 40, '2' * 40
TOOLS = dict(python='/synthetic/python', lake='/synthetic/lake', rustc='/synthetic/rustc', target='x86_64-unknown-linux-gnu')
OBJECTS = {path: format(index + 3, '040x') for index, path in enumerate(e.DEPENDENCIES)}
RELATIVE = '.local/object-model-research/synthetic-projection-runtime'


def interface(export=False):
    value = provider_interface(FROZEN['source_plan']['host_schema'])
    if export:
        formals = [dict(name='mode', ty={'kind': 'word'}, entry=True, ok=True, err=True)]
        formals += [dict(name=name.lower(), ty={'kind': 'host-record', 'name': name}, entry=True,
                         ok=True, err=True, valueInput=True) for name in ('Order', 'Index')]
        formals += [dict(name=name, ty={'kind': 'word'}, entry=False, ok=True, err=False) for name in ('tag', 'payload')]
        value['procedures'].append(dict(name=e.rt.SYMBOL, params=[], keyParams=[], orderParams=[], formals=formals))
    return value


def transcript():
    """Artificial streams validate the receiver, never the compiled semantics."""
    protected = e.protection(FROZEN, RELATIVE)
    data = dict(format='surface-projection-catalog-runtime-1', status=e.PASSED,
        source_revision=REVISION, core_tools_built_from=BUILD, source_objects=deepcopy(OBJECTS),
        artifacts_relative=RELATIVE, contracts=FROZEN, fixtures=e.fixtures(FROZEN, RELATIVE),
        source_files=e.source_files(FROZEN), protection=protected, protection_after=protected,
        coverage=deepcopy(e.COUNTS), separate_cohorts=deepcopy(e.SEPARATE), tools=deepcopy(TOOLS),
        environment=dict(VIVE_LOOP_PROFILE=None, RUSTUP_AUTO_INSTALL='0'),
        source_execution=True, reference_execution=True, native_execution=True, artifacts_verified=True,
        freezes=[dict(path=p, revision=r) for p, r in e.FREEZES.items()], commands=[], git_commands=[],
        artifacts=[], cleanup=[], remaining_outputs=[], recovered_bytes=0, recovered_allocated_bytes=0,
        initializers_before=[dict(path=p, present=False) for p in e.INITIALIZERS])
    data['initializers_after'] = deepcopy(data['initializers_before'])
    fixtures = {row['id']: row for row in data['fixtures']}; artifacts = {}
    for spec in e.obligations(data, FROZEN):
        kind, item, answer, text = spec['kind'], spec.get('unit'), None, ''
        if kind == 'lean': text = 'Lean (version synthetic)\n'
        elif kind == 'rust-version': text = 'rustc synthetic\nhost: ' + TOOLS['target'] + '\n'
        elif kind == 'rust-cfg': text = 'target_pointer_width="64"\ntarget_os="linux"\n'
        elif kind == 'admit': text = 'checked synthetic\n'
        elif kind == 'provider':
            fixture = spec['fixture']
            answer = dict(version=1, entry=fixture['path'], sources=[[fixture['path'], fixture['text']],
                ['$VIVE_ROOT/' + e.c.HOST, e.frozen(e.c.HOST)]], interface=interface())
        elif kind == 'check': answer = dict(status='checked', profile='scalar-0-readonly-host', functions=3, core_admission='not-run')
        elif kind == 'api': answer = e.expected_api(FROZEN)
        else:
            fixture = fixtures[item['group']]
            if kind == 'emit':
                imported = posixpath.relpath(item['group'] + '/provider.vive', item['id'])
                artifact = dict(id=item['id'], core='import ' + imported + '\n\n'
                    'proc surface_export in mode:word val order:Order val index:Index tag?:word payload?:word ok = tag payload err =\n'
                    '  set tag 1\n  set payload 0\n  return ok\nend\n',
                    map=dict(source='source.vive', mappings=[dict(core_line=4, line=9, column=1)]))
                artifacts[item['id']] = artifact; data['artifacts'].append(artifact)
            else: artifact = artifacts[item['id']]
            if kind == 'snapshot':
                entry = '$RUN_ROOT/' + item['id'] + '/generated.vive'
                answer = dict(version=1, entry=entry, sources=[[entry, artifact['core']], [fixture['path'], fixture['text']],
                    ['$VIVE_ROOT/' + e.c.HOST, e.frozen(e.c.HOST)]], interface=interface(True))
                artifact['snapshot'] = answer
            elif kind == 'reference':
                answer = e.reference_expected(item); artifact.update(inputs=e.reference_inputs(item), reference=answer)
            elif kind == 'export':
                text = '// Synthetic Rust text. Not compiled or executed.\n'
                artifact.update(rust=text, observer=e.render_observer(item))
                keys = dict(zip(e.FILES, ('core', 'map', 'inputs', 'rust', 'observer')))
                artifact['files'] = {name: dict(kind='regular-file', canonical='$RUN_ROOT/' + item['id'] + '/' + name,
                    mode='0644', text=json.dumps(artifact[key]) if name.endswith('.json') else artifact[key]) for name, key in keys.items()}
            elif kind == 'native':
                answer = e.native_expected(spec['row'])
                if spec['retire_after']:
                    data['cleanup'].append(dict(path=spec['argv'][0], after_label=spec['label'], completed_commands=len(data['commands']) + 1,
                        active_consumers=[], removed=True, absent_after=True, recovered_bytes=0, recovered_allocated_bytes=0))
        if answer is not None: text = json.dumps(answer)
        data['commands'].append(dict(label=spec['label'], argv=spec['argv'], cwd=spec['cwd'], returncode=0,
            stdout=text, stderr='', protected_before=protected, protected_after=protected))
    data['git_commands'] = [dict(label='git-' + str(index), argv=['git', *argv], cwd='$VIVE_ROOT', returncode=0,
        stdout=text, stderr='') for index, (argv, text) in enumerate(e.git_obligations(data))]
    return data


def synthetic_git(*argv):
    if argv[:2] == ('rev-parse', '--verify') and argv[2].removesuffix('^{commit}') in (REVISION, BUILD):
        return argv[2].removesuffix('^{commit}') + '\n'
    if argv == ('diff', BUILD, REVISION, '--', 'core'): return ''
    if argv[0] == 'rev-parse' and argv[1].startswith(REVISION + ':'):
        return OBJECTS[argv[1].split(':', 1)[1]] + '\n'
    builder = FROZEN['packet']['freezes']['fixture_builder']
    if argv == ('rev-parse', builder['revision'] + ':' + builder['path']): return OBJECTS[builder['path']] + '\n'
    raise ValueError('unexpected synthetic Git read: ' + repr(argv))


class ProjectionCatalogRuntime(unittest.TestCase):
    @classmethod
    def setUpClass(cls): cls.receipt = transcript()

    def validate(self, data):
        with patch.object(e.rt, 'git_read', side_effect=synthetic_git): return e.validate_report(data, FROZEN)

    def test_complete_synthetic_program_has_exact_separate_counts(self):
        self.assertEqual(self.validate(self.receipt), dict(commands=373, groups=7, units=28, Reference=52, native=104, builds=56))
        specs = e.obligations(self.receipt, FROZEN)
        self.assertEqual(sum(spec['kind'] == 'reference' for spec in specs), 28)
        self.assertEqual(sum(spec['kind'] == 'api' for spec in specs), 28)
        self.assertEqual(sum(spec['kind'] == 'native' for spec in specs), 104)
        self.assertEqual(sum(spec.get('retire_after', False) for spec in specs), 56)
        self.assertEqual(len({row['id'] for row in self.receipt['fixtures']}), 7)

    def test_literals_keep_empty_error_overflow_discard_and_skipped_branches(self):
        cases = {row['id']: row for row in FROZEN['packet']['cases']}
        self.assertEqual(cases['count-upper-bound']['expected'], dict(ok=True, words=[1, 4294967295], fault=None))
        for name in ('order-error', 'index-error'):
            self.assertEqual(cases[name]['expected'], dict(ok=True, words=[0, 0], fault=None))
        for name in ('selected-order-overflow', 'discard-overflow', 'nonempty-selects-index-overflow'):
            self.assertEqual(cases[name]['expected'], dict(ok=False, words=[], fault=None))
        self.assertEqual(cases['empty-skips-index-overflow']['expected'], dict(ok=True, words=[1, 0], fault=None))
        self.assertEqual(cases['discard-valid-order']['expected'], dict(ok=True, words=[1, 0], fault=None))

    def test_observer_is_input_only_and_abi_is_authored_word_host_host(self):
        item = e.units(FROZEN)[0]; observer = e.render_observer(item)
        self.assertIn("fn(u64,&'call Order,&'call Index) -> Option<(u64,u64)>", observer)
        self.assertIn('std::hint::black_box(mode)', observer)
        changed = deepcopy(item)
        for row in changed['rows']: row['expected'] = dict(ok=False, words=[999], fault='invented')
        self.assertEqual(e.render_observer(changed), observer)
        upper = next(unit for unit in e.units(FROZEN) if unit['group'] == 'count-upper-bound')
        self.assertNotIn('4294967295', e.render_observer(upper))
        self.assertEqual(e.reference_inputs(item)[0]['inputs'][0], dict(kind='word', value=0))

    def test_fixtures_change_only_one_body_and_rebase_exact_import(self):
        original = e.frozen(e.c.PROVIDER)
        for fixture in self.receipt['fixtures']:
            imported = fixture['text'].splitlines()[0].removeprefix('import ')
            self.assertEqual(posixpath.normpath(posixpath.join(RELATIVE, fixture['id'], imported)), e.c.HOST)
            if fixture['id'] == 'original':
                self.assertIsNone(fixture['mutation'])
                self.assertEqual(fixture['text'].splitlines()[1:], original.splitlines()[1:])
            else:
                mutation = fixture['mutation']
                expected = original.replace(mutation['original_body'], mutation['replacement_body'], 1)
                expected = expected.replace('import ' + mutation['original_import'] + '\n', 'import ' + mutation['relative_import'] + '\n', 1)
                self.assertEqual(fixture['text'], expected)

    def test_missing_duplicate_reordered_incomplete_and_summary_only_receipts_refuse(self):
        for mode in ('missing', 'duplicate', 'reorder', 'attempt', 'exit', 'null-stream', 'coverage', 'summary'):
            data = deepcopy(self.receipt)
            if mode == 'missing': data['commands'].pop()
            elif mode == 'duplicate': data['commands'].append(data['commands'][0])
            elif mode == 'reorder': data['commands'][0], data['commands'][1] = data['commands'][1], data['commands'][0]
            elif mode == 'attempt': data['commands'][0]['outcome'] = 'attempted'
            elif mode == 'exit': data['commands'][0]['returncode'] = 1
            elif mode == 'null-stream': data['commands'][0]['stdout'] = None
            elif mode == 'coverage': data['coverage']['native_observations'] = True
            else: data['artifacts'] = []
            with self.subTest(mode=mode), self.assertRaises(ValueError): self.validate(data)

    def test_changed_literal_in_raw_and_summary_together_still_refuses(self):
        for mode in ('Err-to-Ok', 'trap-to-Ok', 'bool-word', 'alloc', 'mutated-input', 'input-mode', 'input-text'):
            data = deepcopy(self.receipt)
            item = next(row for row in data['artifacts'] if row['id'] == 'ordinary-error-host_order_count-catalog-inline')
            reference = next(row for row in data['commands'] if row['label'] == item['id'] + '-reference')
            native = next(row for row in data['commands'] if row['label'].endswith('-O0-order-error'))
            if mode == 'Err-to-Ok':
                item['reference'][0]['words'] = [1, 0]; reference['stdout'] = json.dumps(item['reference'])
            elif mode == 'trap-to-Ok':
                native = next(row for row in data['commands'] if row['label'].endswith('-O0-discard-overflow'))
                value = json.loads(native['stdout']); value.update(ok=True, words=[1, 0]); native['stdout'] = json.dumps(value)
            elif mode == 'bool-word':
                item['reference'][0]['words'] = [False, 0]; reference['stdout'] = json.dumps(item['reference'])
            elif mode in ('alloc', 'mutated-input'):
                value = json.loads(native['stdout'])
                if mode == 'alloc': value['allocations']['alloc'] = 1
                else: value['unchanged_input'] = False
                native['stdout'] = json.dumps(value)
            else:
                if mode == 'input-mode': item['inputs'][0]['inputs'][0]['value'] = 2
                else: item['inputs'][0]['inputs'][1]['fields'][0]['items'][0]['fields'][0]['items'][0]['value'] = 'other'
                item['files']['inputs.json']['text'] = json.dumps(item['inputs'])
            with self.subTest(mode=mode), self.assertRaises(ValueError): self.validate(data)

    def test_api_snapshot_masks_sources_and_provider_edits_cannot_be_forged(self):
        for mode in ('api', 'mode-kind', 'host-order', 'host-val', 'occupancy', 'marker',
                     'output-val', 'output-val-zero', 'extra-host', 'extra-procedure',
                     'provider-body', 'closure', 'import'):
            data = deepcopy(self.receipt)
            item = data['artifacts'][0]
            snapshot = item['snapshot']; entry = next(p for p in snapshot['interface']['procedures'] if p['name'] == e.rt.SYMBOL)
            if mode == 'api':
                row = next(row for row in data['commands'] if row['label'].endswith('-selected-api'))
                api = json.loads(row['stdout']); api['functions']['run']['parameters'].reverse(); row['stdout'] = json.dumps(api)
            else:
                if mode == 'mode-kind': entry['formals'][0]['ty'] = dict(kind='bool')
                elif mode == 'host-order': entry['formals'][1]['ty']['name'] = 'Index'
                elif mode == 'host-val': entry['formals'][1]['valueInput'] = False
                elif mode == 'occupancy': entry['formals'][-1]['err'] = True
                elif mode == 'marker': snapshot['interface']['nominals'][0]['hostView'] = 1
                elif mode == 'output-val': entry['formals'][-1]['valueInput'] = True
                elif mode == 'output-val-zero': entry['formals'][-1]['valueInput'] = 0
                elif mode == 'extra-host': snapshot['interface']['nominals'].append(dict(name='Unexpected'))
                elif mode == 'extra-procedure': snapshot['interface']['procedures'].append(dict(name='unexpected'))
                elif mode == 'provider-body': snapshot['sources'][1][1] += '# unrelated change\n'
                elif mode == 'closure': snapshot['sources'].reverse()
                else:
                    item['core'] = item['core'].replace('../original/provider.vive', '../other/provider.vive')
                    snapshot['sources'][0][1] = item['core']; item['files']['generated.vive']['text'] = item['core']
                row = next(row for row in data['commands'] if row['label'] == item['id'] + '-snapshot')
                row['stdout'] = json.dumps(snapshot)
            with self.subTest(mode=mode), self.assertRaises(ValueError): self.validate(data)
        value = interface(True)
        # Ordinary scalar inputs may be val or ordinary; neither changes the public ABI.
        for marked in (False, True):
            value['procedures'][-1]['formals'][0]['valueInput'] = marked
            e.check_declaration(value, FROZEN)

    def test_guards_dependency_pins_and_cleanup_are_exact(self):
        for mode in ('head', 'status-path', 'tool-pin', 'source-object', 'git-argv', 'cleanup-label', 'cleanup-count', 'remaining', 'symlink', 'artifact-bytes'):
            data = deepcopy(self.receipt)
            if mode == 'head': data['git_commands'][0]['stdout'] = BUILD + '\n'
            elif mode == 'status-path':
                row = next(row for row in data['git_commands'] if row['argv'][1] == 'status'); row['argv'] = ['git', 'status']
            elif mode == 'tool-pin': data['core_tools_built_from'] = 'main'
            elif mode == 'source-object': data['source_objects']['surface/compiler'] = 'f' * 40
            elif mode == 'git-argv': data['git_commands'][0]['argv'] = ['git', '--version']
            elif mode == 'cleanup-label': data['cleanup'][0]['after_label'] = 'failure-cleanup'
            elif mode == 'cleanup-count': data['cleanup'][0]['completed_commands'] -= 1
            elif mode == 'remaining': data['remaining_outputs'] = ['owned.bin']
            elif mode == 'symlink': data['artifacts'][0]['files']['generated.rs']['kind'] = 'symlink'
            else: data['artifacts'][0]['files']['generated.rs']['text'] += '// changed\n'
            with self.subTest(mode=mode), self.assertRaises(ValueError): self.validate(data)

    def test_strict_json_and_regular_read_refuse_duplicate_nonfinite_symlink(self):
        for text in ('{"x":0,"x":0}', '{"x":NaN}', '{"x":1e999}'):
            with self.subTest(text=text), self.assertRaises(ValueError): e.decode(text)
        with tempfile.TemporaryDirectory() as directory:
            target = Path(directory) / 'target'; target.write_text('same\n')
            link = Path(directory) / 'link'; link.symlink_to(target.name)
            self.assertEqual(e.read_exact(target), 'same\n')
            with self.assertRaises(ValueError): e.read_exact(link)

    def test_timeout_records_attempt_raw_streams_failed_seal_and_no_native_launch(self):
        calls = []
        def process(argv, **kwargs):
            calls.append(argv)
            if argv[0] != 'git':
                error = subprocess.TimeoutExpired(argv, 30, output=b'partial stdout\n', stderr=b'partial stderr\n')
                raise error
            args = argv[1:]
            if args == ['rev-parse', 'HEAD']: text = REVISION + '\n'
            elif args[:2] == ['rev-parse', '--verify']: text = BUILD + '\n'
            elif args[0] in ('status', 'diff'): text = ''
            elif args[0] == 'check-ignore': text = args[1] + '\n'
            elif args[0] == 'rev-parse': text = OBJECTS[args[1].split(':', 1)[1]] + '\n'
            elif args[0] == 'show': text = e.frozen(args[1].split(':', 1)[1])
            else: raise ValueError('unexpected synthetic actor')
            return subprocess.CompletedProcess(argv, 0, text, '')
        parent = e.ROOT / '.local/object-model-research'; parent.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(prefix='projection-synthetic-', dir=parent) as directory:
            out = Path(directory) / 'out'
            with patch.object(e, 'run_process', side_effect=process), patch.object(e.shutil, 'which', side_effect=lambda value: value), \
                 patch.dict(e.os.environ, {}, clear=True), patch('sys.stderr', io.StringIO()), patch('sys.stdout', io.StringIO()):
                result = e.main(['--artifacts', str(out), '--lake', TOOLS['lake'], '--rustc', TOOLS['rustc'], '--core-tools-built-from', BUILD])
            self.assertEqual(result, 1)
            data = e.decode((out / 'report.json').read_text())
            self.assertEqual(data['status'], 'failed'); self.assertIn('TimeoutExpired', data['error'])
            self.assertEqual(len(data['commands']), 1)
            self.assertEqual(data['commands'][0]['outcome'], 'TimeoutExpired')
            self.assertEqual(data['commands'][0]['stdout'], 'partial stdout\n')
            self.assertEqual(data['commands'][0]['stderr'], 'partial stderr\n')
            self.assertEqual(len([argv for argv in calls if argv[0] != 'git']), 1)
            state, sealed, torn = e.journal_api.recover_journal(out / 'report.journal.jsonl')
            self.assertTrue(sealed); self.assertFalse(torn); self.assertEqual(state, data)
            self.assertFalse(data['native_execution']); self.assertEqual(data['remaining_outputs'], [])
            with self.assertRaises(ValueError): self.validate(data)


if __name__ == '__main__': unittest.main()
