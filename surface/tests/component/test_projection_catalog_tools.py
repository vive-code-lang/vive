"""Synthetic tool receipts and fake orchestration; no Source/Core execution."""
from copy import deepcopy
from importlib import import_module
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from surface.tests.fixtures.ordering import provider_interface

e = import_module('surface.tests.projection-catalog.tools')
FROZEN = e.contracts()
FROZEN_TEXTS = {p: e.frozen(p) for p in e.FREEZES}
REVISION, BUILD = '1' * 40, '2' * 40
RELATIVE = '.local/object-model-research/synthetic-projection-tools'
OBJECTS = {p: format(i + 10, '040x') for i, p in enumerate(e.DEPENDENCIES)}
TOOLS = dict(python='/synthetic/python', lake='/synthetic/lake')


def interface():
    result = provider_interface(FROZEN['source_plan']['host_schema'])
    old = next(p for p in result['procedures'] if p['name'] == 'ordering_host')
    old.update(params=[], keyParams=[], orderParams=[], formals=[
        dict(name=name, ty={'kind': 'host-record', 'name': kind}, entry=True, ok=True, err=True,
             valueInput=True, loanFrom=None) for name, kind in (('order', 'Order'), ('index', 'Index'))] +
        [dict(name='result', ty={'kind': 'word'}, entry=False, ok=True, err=True, loanFrom=None)])
    return result


def diagnostic():
    # The frozen group is on line eight after the explicit unused import.
    return dict(code='S_VIEW', message='synthetic whole-graph refusal', line=8, column=7, source='source.vive')


def inspection(spec, report):
    failed = spec['identity'] == 'mixture'
    p, revision = e.revisions(report, FROZEN, spec['identity'], spec['changed'])
    answer = dict(entry='run', revision=revision,
        body=e.body(FROZEN['refusals']['tool_controls'][1 if failed else 0]['files']['source.vive']),
        profile='scalar-0' if failed else 'scalar-0-readonly-host', experiment='provider-bound-edit-v1',
        revision_scope='surface-source-graph-and-core-provider-closure', provider_revision=p,
        core_admission='not-run', validation='surface-check-failed' if failed else 'surface-check-passed',
        boundaries=dict(public_editor='unchanged', source='one root body only',
            provider='checked source declarations; no provider operation executed',
            unbound='compiler, foreign implementations, tests and intent',
            publication='single-file replace; noncooperating writers may race final checks'))
    if failed: answer['diagnostic'] = diagnostic()
    return answer


def streams(spec, report):
    kind = spec['kind']
    if kind == 'python': return 0, 'Python 3.12.0\n', ''
    if kind == 'lean': return 0, 'Lean (version synthetic)\n', ''
    if kind == 'admit': return 0, 'checked synthetic\n', ''
    if kind == 'snapshot':
        sources = e.closure(report, spec['identity'], spec['changed'])
        answer = dict(version=1, entry=sources[0][0], sources=sources, interface=interface())
    elif kind == 'check': answer = dict(status='checked', profile='scalar-0-readonly-host', functions=3, core_admission='not-run')
    elif kind == 'api': answer = e.runtime.expected_api(FROZEN)
    elif kind == 'inspect': answer = inspection(spec, report)
    elif kind == 'stale': return 2, '', json.dumps(dict(status='rejected', code='E_STALE', message='synthetic stale revision'))
    elif kind == 'refuse': return 2, '', json.dumps(dict(status='rejected', diagnostic=diagnostic()))
    else: raise ValueError('unhandled synthetic actor')
    return 0, json.dumps(answer), ''


def transcript():
    """Invented successful tool streams, never evidence of actual admission."""
    report = dict(format='surface-projection-catalog-tools-1', status=e.PASSED,
        source_revision=REVISION, core_tools_built_from=BUILD, source_objects=deepcopy(OBJECTS),
        tools=deepcopy(TOOLS), artifacts_relative=RELATIVE,
        path_basis=dict(repository=['/', 'synthetic', 'vive'], artifacts=['/', 'synthetic', 'vive', *RELATIVE.split('/')]),
        contracts=deepcopy(FROZEN), limits=e.LIMITS, coverage=deepcopy(e.COUNTS),
        execution=dict(source_tools=True, Core_declarations=True, Reference=False, native=False, builds=False),
        environment=dict(VIVE_LOOP_PROFILE=None, RUSTUP_AUTO_INSTALL='0'),
        freezes=[dict(path=p, revision=r) for p, r in e.FREEZES.items()],
        initializers_before=[dict(path=p, present=False) for p in e.INITIALIZERS],
        initializers_after=[dict(path=p, present=False) for p in e.INITIALIZERS],
        tree_before=e.expected_tree(FROZEN, RELATIVE, False), tree_after=e.expected_tree(FROZEN, RELATIVE, True),
        originals_before=e.originals(), originals_after=e.originals(), commands=[], git_commands=[], artifacts=[], cleanup=[])
    report['mutation'] = dict(after_label='stale-inspect-before', before_label='stale-admit-after',
        path='$RUN_ROOT/fixtures/stale/provider.vive', appended=e.COMMENT,
        before=e.provider_text(RELATIVE, 'stale'), after=e.provider_text(RELATIVE, 'stale', True))
    for spec in e.obligations(report, FROZEN):
        code, stdout, stderr = streams(spec, report)
        report['commands'].append(dict(**{k: spec[k] for k in ('label', 'argv', 'cwd', 'timeout')},
            returncode=code, stdout=stdout, stderr=stderr,
            tree_before=e.expected_tree(FROZEN, RELATIVE, spec['changed']), tree_after=e.expected_tree(FROZEN, RELATIVE, spec['changed']),
            originals_before=e.originals(), originals_after=e.originals()))
    report['git_commands'] = [dict(label='git-' + str(i), argv=['git', *argv], cwd='$VIVE_ROOT',
        returncode=0, stdout=text, stderr='') for i, (argv, text) in enumerate(e.git_obligations(report))]
    return report


def synthetic_git(*argv):
    if argv[0] == 'show':
        revision, path = argv[1].split(':', 1)
        if e.FREEZES.get(path) == revision: return FROZEN_TEXTS[path]
    if argv[:2] == ('rev-parse', '--verify') and argv[2].removesuffix('^{commit}') in (REVISION, BUILD):
        return argv[2].removesuffix('^{commit}') + '\n'
    if argv == ('diff', BUILD, REVISION, '--', 'core'): return ''
    if argv[0] == 'rev-parse' and argv[1].startswith(REVISION + ':'):
        return OBJECTS[argv[1].split(':', 1)[1]] + '\n'
    raise ValueError('unexpected synthetic Git read: ' + repr(argv))


class ProjectionCatalogTools(unittest.TestCase):
    @classmethod
    def setUpClass(cls): cls.receipt = transcript()

    def validate(self, report):
        with patch.object(e.runtime.rt, 'git_read', side_effect=synthetic_git): return e.validate_report(report, FROZEN)

    def test_complete_synthetic_receipt_has_only_two_tool_histories(self):
        result = self.validate(self.receipt)
        self.assertEqual(result, dict(commands=21, histories=2, provider_admissions=4, snapshots=4,
                                     stale_refusals=1, whole_graph_refusals=1, Reference=0, native=0, builds=0))
        specs = e.obligations(self.receipt, FROZEN)
        self.assertEqual(sum(s['kind'] == 'snapshot' for s in specs), 4)
        self.assertEqual(sum(s['kind'] == 'inspect' for s in specs), 3)
        self.assertEqual(sum(s['kind'] == 'api' for s in specs), 4)
        self.assertEqual(len(self.receipt['git_commands']), 6 + len(e.DEPENDENCIES) + len(e.FREEZES) + 4 * 21 + 2)

    def test_exact_source_and_single_provider_append_are_preserved(self):
        old = e.expected_tree(FROZEN, RELATIVE, False); new = e.expected_tree(FROZEN, RELATIVE, True)
        changes = [p for p in old if old[p] != new[p]]
        self.assertEqual(changes, ['fixtures/stale/provider.vive'])
        self.assertEqual(new[changes[0]]['text'], old[changes[0]]['text'] + '# catalogue freshness comment\n')
        self.assertEqual(old['fixtures/stale/source.vive']['mode'], '0640')
        self.assertIn('import unused;', new['fixtures/mixture/source.vive']['text'])
        self.assertIn('resource Ticket;', new['fixtures/mixture/unused.vive']['text'])
        before = e.revisions(self.receipt, FROZEN, 'stale', False)
        after = e.revisions(self.receipt, FROZEN, 'stale', True)
        self.assertNotEqual(before[0], after[0]); self.assertNotEqual(before[1], after[1])
        request = next(s for s in e.obligations(self.receipt, FROZEN) if s['kind'] == 'stale')
        self.assertEqual(request['argv'][request['argv'].index('--expect') + 1], before[1])

    def test_missing_reordered_duplicate_failed_or_uncaptured_actors_refuse(self):
        for mode in ('missing', 'reordered', 'duplicate', 'status', 'bool-status', 'lost-stream', 'attempted', 'wrong-argv', 'wrong-cwd', 'wrong-timeout'):
            value = deepcopy(self.receipt); row = value['commands'][0]
            if mode == 'missing': value['commands'].pop()
            elif mode == 'reordered': value['commands'][0], value['commands'][1] = value['commands'][1], value['commands'][0]
            elif mode == 'duplicate': value['commands'][1] = deepcopy(row)
            elif mode == 'status': row['returncode'] = 1
            elif mode == 'bool-status': row['returncode'] = False
            elif mode == 'lost-stream': row['stderr'] = None
            elif mode == 'attempted': row['outcome'] = 'attempted'
            elif mode == 'wrong-argv': row['argv'][-1] = '-c'
            elif mode == 'wrong-cwd': row['cwd'] = '$VIVE_ROOT/core'
            else: row['timeout'] = 10000
            with self.subTest(mode=mode), self.assertRaises(ValueError): self.validate(value)

    def test_stale_and_mixture_are_actual_distinct_refusals(self):
        for mode in ('success', 'tool-crash', 'wrong-code', 'stdout-error', 'bool-coordinate', 'inspection-success'):
            value = deepcopy(self.receipt)
            stale = next(r for r in value['commands'] if r['label'] == 'stale-apply')
            mixture = next(r for r in value['commands'] if r['label'] == 'mixture-check-only')
            if mode == 'success': stale['returncode'] = 0
            elif mode == 'tool-crash': stale['returncode'] = -11
            elif mode == 'wrong-code': stale['stderr'] = json.dumps(dict(status='rejected', code='E_INVALID', message='no'))
            elif mode == 'stdout-error': mixture['stdout'], mixture['stderr'] = mixture['stderr'], ''
            elif mode == 'bool-coordinate':
                answer = json.loads(mixture['stderr']); answer['diagnostic']['line'] = True; mixture['stderr'] = json.dumps(answer)
            else:
                row = next(r for r in value['commands'] if r['label'] == 'mixture-inspect-only')
                answer = json.loads(row['stdout']); answer['validation'] = 'surface-check-passed'; row['stdout'] = json.dumps(answer)
            with self.subTest(mode=mode), self.assertRaises(ValueError): self.validate(value)

    def test_bytes_modes_kinds_inventory_and_original_host_protection_refuse(self):
        for mode in ('source', 'mode', 'symlink', 'residue', 'empty-dir', 'body', 'host', 'crlf', 'wrong-append'):
            value = deepcopy(self.receipt); row = value['commands'][10]; tree = row['tree_after']
            name = 'fixtures/stale/source.vive'
            if mode == 'source': tree[name]['text'] += '// changed\n'
            elif mode == 'mode': tree[name]['mode'] = '0644'
            elif mode == 'symlink': tree[name]['kind'] = 'symlink'
            elif mode == 'residue': tree['fixtures/stale/.edit.tmp'] = dict(kind='regular-file', text='leftover')
            elif mode == 'empty-dir': tree['fixtures/stale/residue'] = dict(kind='directory', mode='0750')
            elif mode == 'body': tree['requests/body.vive']['text'] = '{ return Err(); }'
            elif mode == 'host': row['originals_after']['$VIVE_ROOT/' + e.HOST]['text'] += '# changed\n'
            elif mode == 'crlf': tree[name]['text'] = tree[name]['text'].replace('\n', '\r\n')
            else: value['mutation']['appended'] = '# another comment\n'
            with self.subTest(mode=mode), self.assertRaises(ValueError): self.validate(value)

    def test_metadata_api_and_revision_claims_bind_raw_inputs(self):
        for mode in ('provider-source', 'host-schema', 'mask', 'imported-header', 'API', 'old-revision', 'path-basis', 'forged-body', 'bool-version'):
            value = deepcopy(self.receipt)
            row = next(r for r in value['commands'] if r['label'] == 'stale-snapshot-after'); answer = json.loads(row['stdout'])
            if mode == 'provider-source': answer['sources'][0][1] = answer['sources'][0][1].removesuffix(e.COMMENT)
            elif mode == 'host-schema': answer['interface']['nominals'][0]['hostView'] = False
            elif mode == 'mask':
                selected = next(p for p in answer['interface']['procedures'] if p['name'] == 'host_order_count')
                selected['formals'][0]['err'] = False
            elif mode == 'imported-header':
                selected = next(p for p in answer['interface']['procedures'] if p['name'] == 'ordering_host')
                selected['formals'][-1]['err'] = False
            elif mode == 'bool-version': answer['version'] = True
            elif mode == 'API':
                row = next(r for r in value['commands'] if r['label'] == 'stale-full-api-after'); answer = json.loads(row['stdout']); answer['module'] = 'changed'
            elif mode == 'path-basis': value['path_basis']['repository'][-1] = 'another'
            else:
                row = next(r for r in value['commands'] if r['label'] == 'stale-inspect-after'); answer = json.loads(row['stdout'])
                if mode == 'old-revision': answer['revision'] = e.revisions(value, FROZEN, 'stale', False)[1]
                else: answer['body'] = '{ return Err(); }'
            row['stdout'] = json.dumps(answer)
            with self.subTest(mode=mode), self.assertRaises(ValueError): self.validate(value)

    def test_exact_guard_sequence_and_nonruntime_scope_cannot_be_erased(self):
        for mode in ('missing-guard', 'guard-bool', 'guard-argv', 'object', 'initializer', 'counts', 'runtime-claim', 'freeze'):
            value = deepcopy(self.receipt)
            if mode == 'missing-guard': value['git_commands'].pop()
            elif mode == 'guard-bool': value['git_commands'][0]['returncode'] = False
            elif mode == 'guard-argv': value['git_commands'][0]['argv'][-1] = 'main'
            elif mode == 'object': value['source_objects'][e.DEPENDENCIES[0]] = 'f' * 40
            elif mode == 'initializer': value['initializers_after'][0]['present'] = True
            elif mode == 'counts': value['coverage']['histories'] = True
            elif mode == 'runtime-claim': value['execution']['native'] = True
            else: value['freezes'][0]['revision'] = '0' * 40
            with self.subTest(mode=mode), self.assertRaises(ValueError): self.validate(value)

    def test_json_and_regular_file_reads_fail_closed(self):
        for text in ('{"a":1,"a":2}', '{"a":NaN}', '{"a":1e999}'):
            with self.subTest(text=text), self.assertRaises(ValueError): e.decode(text)
        with tempfile.TemporaryDirectory() as name:
            root = Path(name); source = root / 'source.vive'; source.write_bytes(b'module test;\r\n')
            with self.assertRaises(ValueError): e.read_exact(source)
            source.write_text('module test;\n'); alias = root / 'alias'; alias.symlink_to(source)
            with self.assertRaises(ValueError): e.read_exact(alias)

    def test_interrupted_first_fake_actor_retains_streams_and_never_launches_core(self):
        with tempfile.TemporaryDirectory() as name:
            root = Path(name).resolve(); out = root / '.local/object-model-research/replay'
            for path in e.FREEZES:
                target = root / path; target.parent.mkdir(parents=True, exist_ok=True)
                target.write_text(e.frozen(path)); target.chmod(0o644)
            launched = []
            def fake(argv, **kwargs):
                argv = list(map(str, argv)); launched.append(argv)
                if argv[0] != 'git':
                    error = KeyboardInterrupt('synthetic interruption'); error.stdout = 'partial stdout'; error.stderr = 'partial stderr'; raise error
                a = argv[1:]
                if a == ['rev-parse', 'HEAD']: text = REVISION + '\n'
                elif a[:2] == ['rev-parse', '--verify']: text = BUILD + '\n'
                elif a[0] == 'rev-parse': text = OBJECTS[a[1].split(':', 1)[1]] + '\n'
                elif a[0] in ('status', 'diff'): text = ''
                elif a[0] == 'check-ignore': text = a[1] + '\n'
                elif a[0] == 'show': text = e.frozen(a[1].split(':', 1)[1])
                else: raise ValueError('unexpected fake Git')
                return subprocess.CompletedProcess(argv, 0, text, '')
            with patch.object(e, 'ROOT', root), patch.object(e, 'run_process', side_effect=fake), \
                    patch.object(e.shutil, 'which', side_effect=lambda p: p), patch.dict(e.os.environ, {}, clear=True), \
                    self.assertRaises(KeyboardInterrupt):
                e.main(['--artifacts', str(out), '--lake', '/synthetic/lake', '--core-tools-built-from', BUILD])
            report = e.decode((out / 'report.json').read_text())
            self.assertEqual(report['status'], 'failed'); self.assertEqual(len(report['commands']), 1)
            row = report['commands'][0]
            self.assertEqual((row['outcome'], row['stdout'], row['stderr']), ('KeyboardInterrupt', 'partial stdout', 'partial stderr'))
            self.assertEqual(sum(a[0] != 'git' for a in launched), 1)
            self.assertNotIn('coverage', report)
            with patch.object(e, 'ROOT', root), self.assertRaises(FileExistsError):
                e.main(['--artifacts', str(out), '--lake', '/synthetic/lake', '--core-tools-built-from', BUILD])


if __name__ == '__main__': unittest.main()
