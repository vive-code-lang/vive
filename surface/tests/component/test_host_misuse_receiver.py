"""Synthetic receipt/fake-actor controls, never compiler or runtime qualification."""
from copy import deepcopy
from importlib import import_module
import io
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

e = import_module('surface.tests.host-ordering.algorithm.misuse_evidence')
runner = import_module('surface.tests.host-ordering.algorithm.run_misuse')
PLAN, OLD, BEHAVIOR = e.contracts()
BLOBS = {p: e.frozen(p) for p in e.FREEZES}
REVISION, BUILD = '1' * 40, '2' * 40
OBJECTS = {p: format(i + 3, '040x') for i, p in enumerate(e.DEPENDENCIES)}
TOOLS = dict(python='/test/python', lake='/test/lake')


def tool_state(paths):
    return {k: dict(path=str(p), canonical=str(p), kind='regular-file', mode='0755',
                   device=1, inode=i + 1, size=10, mtime_ns=20) for i, (k, p) in enumerate(paths.items())}


def interface(case=None):
    value = dict(nominals=[dict(name=r['name'], params=[], resource=False, hostOwned=False, anchor=None,
        constructible=True, hostView=True, fields=[dict(name=f['name'], ty=deepcopy(f['type'])) for f in r['fields']])
        for r in OLD['host_schema']], procedures=[dict(name='ordering_host')])
    for name, inputs in e.base.SIGNATURES.items():
        fs = [dict(name=n, ty={'kind': 'word'} if ty == 'word' else {'kind': 'host-record', 'name': ty},
            entry=True, ok=True, err=True, valueInput=True, loanFrom=None) for n, ty in inputs]
        fs.append(dict(name='result', ty={'kind': 'word'}, entry=False, ok=True, err=False, loanFrom=None))
        if case and name == 'host_order_desc':
            selected = case['checked_core_selected']; fs[1]['ty'] = {'kind': selected['input_types'][1]}
            fs[2]['err'] = selected['result']['err']
        value['procedures'].append(dict(name=name, params=[], keyParams=[], orderParams=[], formals=fs))
    return value


def transcript(relative='.local/synthetic-host-misuse', tools=None):
    tools = tools or TOOLS
    data = dict(status=e.PASSED, coverage=deepcopy(e.COUNTS), source_revision=REVISION, core_tools_built_from=BUILD,
        source_objects=deepcopy(OBJECTS), artifacts_relative=relative, source_runtime_execution=False,
        reference_execution=True, native_execution=False, artifacts_verified=True,
        contracts=dict(plan=PLAN, source_plan=OLD, behavior=BEHAVIOR), tools=tools, commands=[], git_commands=[],
        freezes=[dict(path=p, revision=r) for p, r in e.FREEZES.items()],
        initializers_before=[dict(path=p, present=False) for p in e.INITIALIZERS],
        initializers_after=[dict(path=p, present=False) for p in e.INITIALIZERS])
    data['fixtures'] = [e.fixture(c, PLAN, relative) for c in PLAN['refusal_cases']]
    fixtures = {f['id']: f for f in data['fixtures']}; data['direct_inputs'] = e.direct_inputs(PLAN, BEHAVIOR)
    data['protection'] = dict(originals={p: [dict(path='.', resolved='$VIVE_ROOT/' + p, kind='regular-file',
        mode='0644', hex=BLOBS[p].encode().hex())] for p in (e.SOURCE, e.PROVIDER, e.HOST)},
        fixtures={f['id']: e.expected_tree(f, PLAN) for f in data['fixtures']},
        direct_inputs=[dict(path='.', resolved='$RUN_ROOT/direct-inputs.json', kind='regular-file', mode='0640',
                            hex=(json.dumps(data['direct_inputs']) + '\n').encode().hex())])
    data['tool_state'] = tool_state(dict(**tools, vive='$VIVE_ROOT/core/.lake/build/bin/vive', declarations='$VIVE_ROOT/core/.lake/build/bin/declarations'))
    for spec in e.obligations(data, PLAN):
        kind = spec['kind']; row = dict(label=spec['label'], argv=spec['argv'], cwd=spec['cwd'], returncode=0, stdout='', stderr='',
            protected_before=deepcopy(data['protection']), protected_after=deepcopy(data['protection']),
            tools_before=deepcopy(data['tool_state']), tools_after=deepcopy(data['tool_state']))
        if kind == 'lean': row['stdout'] = 'Lean (version synthetic)\n'
        elif kind == 'admit': row['stdout'] = 'checked synthetic\n'
        elif kind == 'snapshot':
            case = spec.get('case'); item = fixtures[case['id']] if case else None
            entry = item['provider_path'] if item else '$VIVE_ROOT/' + e.PROVIDER
            text = item['provider'] if item else BLOBS[e.PROVIDER]
            row['stdout'] = json.dumps(dict(version=1, entry=entry, sources=[[entry, text], ['$VIVE_ROOT/' + e.HOST, BLOBS[e.HOST]]], interface=interface(case)))
        elif kind == 'refusal':
            row.update(returncode=2, stderr=json.dumps(dict(status='rejected', diagnostic=dict(code='S_LIBRARY', message='Synthetic binding refusal'))),
                products_before=e.expected_products(spec['publication'], PLAN), products_after=e.expected_products(spec['publication'], PLAN))
        elif kind == 'reference':
            value = dict(id=PLAN['direct_core_sibling']['id'], **PLAN['direct_core_sibling']['expected_reference'],
                allocations=0, owners_created=0, owners_released=[], elements_held=0,
                byte_regions=e.rt.transport.text_regions(data['direct_inputs'][0]['inputs']))
            data['direct_reference'] = [value]; row['stdout'] = json.dumps([value])
        data['commands'].append(row)
    for i, (argv, stdout) in enumerate(e.git_obligations(data)):
        data['git_commands'].append(dict(label='git-' + str(i), argv=['git', *argv], cwd='$VIVE_ROOT', returncode=0, stdout=stdout, stderr=''))
    return data


def synthetic_git(*argv):
    if argv == ('rev-parse', 'HEAD'): return REVISION + '\n'
    if argv[:2] == ('rev-parse', '--verify'):
        value = argv[2].removesuffix('^{commit}')
        if value in (REVISION, BUILD): return value + '\n'
    if argv == ('diff', BUILD, REVISION, '--', 'core'): return ''
    if argv == ('status', '--porcelain', '--', *e.DEPENDENCIES, *e.INITIALIZERS): return ''
    if argv[0] == 'check-ignore': return argv[1] + '\n'
    if argv[0] == 'rev-parse' and argv[1].startswith(REVISION + ':'): return OBJECTS[argv[1].split(':', 1)[1]] + '\n'
    if argv[0] == 'show':
        revision, path = argv[1].split(':', 1)
        if revision == e.FREEZES[path]: return BLOBS[path]
    raise ValueError('unknown synthetic misuse Git request: ' + repr(argv))


class HostMisuseReceiver(unittest.TestCase):
    @classmethod
    def setUpClass(cls): cls.receipt = transcript()

    def validate(self, value):
        with patch.object(e.rt, 'git_read', side_effect=synthetic_git): return e.validate_report(value, PLAN, OLD, BEHAVIOR)

    def test_complete_synthetic_receipt_separates_refusal_and_behavior(self):
        self.assertEqual(self.validate(self.receipt), e.COUNTS)
        self.assertEqual(len(self.receipt['commands']), 42)
        self.assertEqual(len(e.publications(PLAN)), 24)
        self.assertEqual(self.receipt['direct_inputs'][0]['inputs'][1]['value'], 18446744073709551615)
        self.assertFalse(self.receipt['source_runtime_execution'])

    def test_exact_local_edits_preserve_siblings_and_public_wrapper(self):
        fixtures = self.receipt['fixtures']; subject = PLAN['subject']
        original = BLOBS[e.PROVIDER].replace('import ../../../../core/bench/defradb-ordering/host.vive\n', '')
        before = subject['header_before'] + '\n' + subject['body_before'] + 'end\n'
        for case, item in zip(PLAN['refusal_cases'], fixtures):
            provider = item['provider'].replace(item['changes']['relative_import'] + '\n', '')
            delta = case['core_delta']
            after = delta['header_after'] + '\n' + delta['body_after'] + 'end\n' if delta else before
            self.assertEqual(provider.replace(after, ''), original.replace(before, ''))
            self.assertIn(subject['public_signature'], item['source'])
            self.assertIn('return host_order_desc(order, condition);', item['source'])
        self.assertIn('position:Count', fixtures[0]['source'])
        self.assertNotIn(subject['header_before'], fixtures[1]['provider'])
        self.assertIn('err = result\n  set result 0\n  return err\nend', fixtures[2]['provider'])

    def test_missing_duplicate_or_reordered_actors_reject(self):
        for action in ('missing', 'duplicate', 'order'):
            data = deepcopy(self.receipt)
            if action == 'missing': data['commands'].pop(3)
            elif action == 'duplicate': data['commands'].append(deepcopy(data['commands'][0]))
            else: data['commands'][1:3] = data['commands'][1:3][::-1]
            with self.subTest(action=action), self.assertRaises(ValueError): self.validate(data)

    def test_core_refusal_or_incomplete_schema_cannot_be_detection(self):
        for part in ('admit', 'host', 'mask', 'kind', 'loan', 'sibling', 'version', 'output-val'):
            data = deepcopy(self.receipt)
            if part == 'admit': data['commands'][3].update(returncode=65, stdout='', stderr='Core refused')
            else:
                row = data['commands'][4]; value = json.loads(row['stdout']); proc = value['interface']['procedures'][5]
                if part == 'host': value['interface']['nominals'][0]['fields'].pop()
                elif part == 'mask': proc['formals'][0]['err'] = False
                elif part == 'kind': proc['formals'][1]['ty'] = {'kind': 'bool'}
                elif part == 'loan': proc['formals'][2]['loanFrom'] = 0
                elif part == 'sibling': value['interface']['procedures'][1]['formals'][0]['name'] = 'different'
                elif part == 'version': value['version'] = True
                elif part == 'output-val': proc['formals'][2]['valueInput'] = True
                row['stdout'] = json.dumps(value)
            with self.subTest(part=part), self.assertRaises(ValueError): self.validate(data)

    def test_wrong_refusal_or_stale_success_stdout_rejects(self):
        for part in ('code', 'status', 'exit', 'bool-exit', 'stdout', 'interrupted'):
            data = deepcopy(self.receipt); row = data['commands'][5]
            if part in ('code', 'status'):
                error = json.loads(row['stderr'])
                if part == 'code': error['diagnostic']['code'] = 'S_SIGNATURE'
                else: error['status'] = 'tool-error'
                row['stderr'] = json.dumps(error)
            elif part == 'exit': row['returncode'] = 3
            elif part == 'bool-exit': row['returncode'] = True
            elif part == 'stdout': row['stdout'] = '{"status":"checked"}\n'
            else: row['outcome'] = 'KeyboardInterrupt'
            with self.subTest(part=part), self.assertRaises(ValueError): self.validate(data)

    def test_source_provider_import_and_closure_bytes_are_bound(self):
        for part in ('source', 'provider', 'import', 'closure', 'schema-order'):
            data = deepcopy(self.receipt)
            if part == 'source': data['fixtures'][0]['source'] += '\n'
            elif part == 'provider': data['fixtures'][0]['provider'] = data['fixtures'][0]['provider'].replace('return ok', 'return err', 1)
            elif part == 'import': data['fixtures'][0]['changes']['resolved_host'] = '$RUN_ROOT/other.vive'
            else:
                row = data['commands'][4]; value = json.loads(row['stdout'])
                if part == 'closure': value['sources'][1][1] += '\n'
                else: value['sources'].reverse()
                row['stdout'] = json.dumps(value)
            with self.subTest(part=part), self.assertRaises(ValueError): self.validate(data)

    def test_product_bytes_modes_kinds_and_absence_cannot_change(self):
        for part in ('bytes', 'mode', 'symlink', 'absent', 'unrelated-file'):
            data = deepcopy(self.receipt); row = data['commands'][5]
            value = row['products_after']['product.keep'][0]
            if part == 'bytes': value['hex'] = b'changed'.hex()
            elif part == 'mode': value['mode'] = '0600'
            elif part == 'symlink': value.update(kind='symlink', target='other')
            elif part == 'absent': data['commands'][6]['products_after']['product.map'][0].update(kind='regular-file', mode='0644', hex='')
            else: row['protected_after']['fixtures'][PLAN['refusal_cases'][0]['id']].append(dict(path='extra', kind='regular-file'))
            with self.subTest(part=part), self.assertRaises(ValueError): self.validate(data)

    def test_wrong_direct_error_fault_input_or_raw_summary_rejects(self):
        for part in ('success', 'payload', 'fault', 'bool', 'word', 'regions', 'summary'):
            data = deepcopy(self.receipt); row = next(r for r in data['commands'] if r['label'] == 'direct-reference')
            answer = json.loads(row['stdout'])
            if part == 'word': data['direct_inputs'][0]['inputs'][1]['value'] = 4294967295
            elif part == 'summary': data['direct_reference'][0]['words'] = [0]
            else:
                if part == 'success': answer[0].update(ok=True, words=[0])
                elif part == 'payload': answer[0]['words'] = [0]
                elif part == 'fault': answer[0]['fault'] = 'domain trap'
                elif part == 'bool': answer[0]['ok'] = 0
                elif part == 'regions': answer[0]['byte_regions'] = []
                row['stdout'] = json.dumps(answer); data['direct_reference'] = answer
            with self.subTest(part=part), self.assertRaises(ValueError): self.validate(data)

    def test_dependency_guard_tool_and_stream_corruptions_reject(self):
        changes = [lambda d: d['git_commands'].pop(), lambda d: d['commands'][0].pop('stderr'),
            lambda d: d['commands'][0]['argv'].append('--different'), lambda d: d['commands'][0].update(cwd='$RUN_ROOT'),
            lambda d: d['commands'][0]['tools_after']['lake'].update(inode=100),
            lambda d: d['source_objects'].update({e.SOURCE: 'f' * 40}), lambda d: d.update(artifacts_verified=1),
            lambda d: d.update(native_execution=True), lambda d: d['git_commands'][0].update(returncode=False)]
        for change in changes:
            data = deepcopy(self.receipt); change(data)
            with self.subTest(change=change), self.assertRaises(ValueError): self.validate(data)

    def test_duplicate_fields_and_unsafe_artifact_paths_refuse(self):
        with self.assertRaises(ValueError): e.decode('{"ok":false,"ok":true}')
        for path in ('.local', '.local/../other', '/tmp/output', '.local/a//b'):
            with self.subTest(path=path), self.assertRaises(ValueError): e.relative_root(path)

    def test_fake_actor_orchestration_preserves_every_product(self):
        """Materialize only fixture text; every Git/compiler/Lean actor is fake."""
        with tempfile.TemporaryDirectory(dir=e.ROOT / '.local') as temporary:
            out = Path(temporary) / 'fake'; relative = out.relative_to(e.ROOT).as_posix()
            tools = dict(python=str(Path(sys.executable).absolute()).replace(str(e.ROOT), '$VIVE_ROOT'), lake='/test/lake')
            receipt = transcript(relative, tools); actors = iter(receipt['commands']); observed = []
            def fake_process(argv, *, cwd, timeout, **kwargs):
                if argv[0] == 'git': return subprocess.CompletedProcess(argv, 0, synthetic_git(*argv[1:]), '')
                row = next(actors); normalized = lambda s: str(s).replace(str(out), '$RUN_ROOT').replace(str(e.ROOT), '$VIVE_ROOT')
                self.assertEqual(list(map(normalized, argv)), row['argv']); self.assertEqual(normalized(cwd), row['cwd'])
                observed.append(row['label']); return subprocess.CompletedProcess(argv, row['returncode'], row['stdout'], row['stderr'])
            args = ['run_misuse.py', '--lake', '/test/lake', '--core-tools-built-from', BUILD, '--artifacts', str(out)]
            with patch('sys.argv', args), patch.object(runner, 'run_process', side_effect=fake_process), \
                 patch.object(runner.shutil, 'which', side_effect=lambda p: p), patch.object(runner, 'capture_tools', side_effect=tool_state), \
                 patch.object(e.rt, 'git_read', side_effect=synthetic_git), patch('sys.stdout', new=io.StringIO()):
                self.assertEqual(runner.main(), 0)
            data = e.decode((out / 'report.json').read_text()); self.assertEqual(self.validate(data), e.COUNTS)
            self.assertEqual(len(observed), 42); self.assertIsNone(next(actors, None))
            for pub in e.publications(PLAN):
                product = out / pub['directory'] / 'product.keep'
                self.assertEqual(product.exists(), pub['state'] == 'existing')
                if product.exists(): self.assertEqual(product.read_text(), 'vive-preserve-misuse-output\n')

    def test_interrupted_actor_retains_streams_and_post_protection(self):
        with tempfile.TemporaryDirectory(dir=e.ROOT / '.local') as temporary:
            out = Path(temporary) / 'interrupted'
            error = KeyboardInterrupt('synthetic signal'); error.stdout = 'partial stdout'; error.stderr = 'partial stderr'
            def fake_process(argv, **kwargs):
                if argv[0] == 'git': return subprocess.CompletedProcess(argv, 0, synthetic_git(*argv[1:]), '')
                raise error
            args = ['run_misuse.py', '--lake', '/test/lake', '--core-tools-built-from', BUILD, '--artifacts', str(out)]
            with patch('sys.argv', args), patch.object(runner, 'run_process', side_effect=fake_process), \
                 patch.object(runner.shutil, 'which', side_effect=lambda p: p), patch.object(runner, 'capture_tools', side_effect=tool_state), \
                 patch.object(e.rt, 'git_read', side_effect=synthetic_git), self.assertRaises(KeyboardInterrupt): runner.main()
            data = e.decode((out / 'report.json').read_text()); self.assertEqual(data['status'], 'failed')
            row = data['commands'][0]; self.assertEqual(row['outcome'], 'KeyboardInterrupt')
            self.assertEqual(row['stdout'], 'partial stdout'); self.assertEqual(row['stderr'], 'partial stderr')
            self.assertEqual(row['protected_before'], row['protected_after']); self.assertEqual(row['tools_before'], row['tools_after'])
            self.assertEqual(data['coverage'], {k: 0 for k in e.COUNTS})

    def test_startup_failure_retains_raw_diagnostics(self):
        with tempfile.TemporaryDirectory(dir=e.ROOT / '.local') as temporary:
            out = Path(temporary) / 'failed'; error = FileNotFoundError('synthetic missing Git')
            error.stdout = 'startup stdout'; error.stderr = 'startup stderr'
            args = ['run_misuse.py', '--lake', '/test/lake', '--core-tools-built-from', BUILD, '--artifacts', str(out)]
            with patch('sys.argv', args), patch.object(runner, 'run_process', side_effect=error), patch('sys.stderr', new=io.StringIO()):
                self.assertEqual(runner.main(), 1)
            data = e.decode((out / 'report.json').read_text()); self.assertEqual(data['status'], 'failed')
            self.assertEqual(data['commands'], []); self.assertEqual(data['git_commands'][0]['stdout'], 'startup stdout')
            self.assertEqual(data['git_commands'][0]['stderr'], 'startup stderr')


if __name__ == '__main__': unittest.main()
