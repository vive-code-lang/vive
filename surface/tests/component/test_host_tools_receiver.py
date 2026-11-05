"""Synthetic host-tools protocol controls, not compiler/runtime qualification.

No Source/Core/Rust command runs. The complete artificial transcript exercises
strict receipt logic and existing Git-blob identities; it authenticates nothing.
"""
from copy import deepcopy
from importlib import import_module
import json
from pathlib import Path
import unittest
from unittest.mock import patch

e = import_module('surface.tests.host-ordering.source_tools_evidence')
PLAN, SOURCE, BEHAVIOR, PROVIDERS = e.contracts()
REVISION, BUILD = '1' * 40, '2' * 40
RELATIVE = '.local/synthetic-host-tools'
BASIS = dict(repository=str(e.ROOT), artifacts=str(e.ROOT / RELATIVE))
TOOLS = dict(python='/test/python', lake='/test/lake', rustc='/test/rustc', target='x86_64-unknown-linux-gnu')
OBJECTS = {path: format(i + 3, '040x') for i, path in enumerate(e.DEPENDENCIES)}
EVENTS = e.actor_program(PLAN, SOURCE, BEHAVIOR, PROVIDERS, TOOLS, BASIS)
ACTORS = [event for event in EVENTS if event['action'] == 'command']
HISTORIES = {history['id']: history for history in PLAN['histories']}


def interface(item=None, reordered=False):
    rows = deepcopy(SOURCE['host_schema'])
    if reordered: rows[1]['fields'].reverse()
    result = dict(nominals=[dict(name=row['name'], params=[], resource=False, hostOwned=False, hostView=True,
                  anchor=None, constructible=True, fields=[dict(name=f['name'], ty=f['type']) for f in row['fields']]) for row in rows], procedures=[])
    if item:
        formals = [dict(name='root' + str(i), ty={'kind': 'host-record', 'name': name}, entry=True, ok=True, err=True,
                        valueInput=True, loanFrom=None) for i, name in enumerate(item['input_records'])]
        formals += [dict(name='out' + str(i), ty={'kind': 'word'}, entry=False, ok=True, err=False, loanFrom=None) for i in range(2)]
        result['procedures'] = [dict(name='surface_export', params=[], keyParams=[], orderParams=[], formals=formals)]
    return result


def context(spec, *, direct=False):
    history = HISTORIES[spec['history']]; selected = spec['selected']; files = spec['source_files']
    contract = e.api(history, SOURCE, only=selected == 'only_order', reordered=spec.get('reordered', False))
    calls = ([] if selected == 'only_order' or (history['edit_file'] == 'source.vive' and history['edited_body'] in files['source.vive']) else
             ['first_desc7'] if history['edit_file'] == 'source.vive' else ['lib.ordering.keep'])
    functions = {selected: dict(parameters=[[n, ty, 'view'] for n, ty in contract['functions'][selected]['parameters']],
                               result=contract['functions'][selected]['result'], body=e.body(history, files, selected), calls=calls)}
    for called in calls:
        functions[called] = dict(parameters=[['order', {'host': 'Order'}, 'view']] if called == 'first_desc7' else
                                [['order', {'host': 'Order'}, 'view'], ['index', {'host': 'Index'}, 'view']],
                                result='Reply' if called == 'first_desc7' else 'lib.ordering.Reply',
                                body='Core binding' if called == 'first_desc7' else 'omitted; use --expand lib.ordering.keep')
    answer = dict(module=contract['module'], entry=selected, hosts=contract['hosts'], domains=contract['domains'],
                  sums=contract.get('sums', {}), resources={}, functions=functions,
                  boundaries=dict(core_admission='not-run', signatures='not behavior summaries',
                                  revision='enclosing combined source revision; compiler, foreign implementations, tests and intent unbound' if direct else 'Source only'))
    if direct: return answer
    answer.update(profile='scalar-0-readonly-host', revision=e.source_revision(files), validation='surface-check-passed')
    source_hosts = deepcopy(SOURCE['host_schema'] if len(files) > 1 else SOURCE['host_schema'][:2])
    if spec.get('reordered'): source_hosts[1]['fields'].reverse()
    source = {key: answer[key] for key in ('module', 'entry', 'profile', 'revision', 'validation', 'boundaries')}
    source.update(format='source', files=files, hosts=source_hosts)
    if spec['format'] == 'source': return source
    if spec['format'] == 'structured': return answer
    size = lambda obj: len(json.dumps(obj, separators=(',', ':'), ensure_ascii=False).encode())
    return source if size(source) < size(answer) else answer


def synthetic_receipt():
    data = dict(status=e.PASSED, source_revision=REVISION, core_tools_built_from=BUILD, source_objects=deepcopy(OBJECTS),
                artifacts_relative=RELATIVE, revision_path_basis={key: list(Path(value).parts) for key, value in BASIS.items()},
                source_execution=True, reference_execution=True, native_execution=True, tools=deepcopy(TOOLS),
                contracts=dict(plan=PLAN, source_plan=SOURCE, behavior=BEHAVIOR, providers=PROVIDERS),
                freezes=[dict(path=path, revision=revision) for path, revision in e.FREEZES.items()],
                coverage=deepcopy(e.COUNTS), commands=[], artifacts=[], git_commands=[], cleanup=[], recovered_allocated_bytes=0)
    data.update(artifacts_verified=True, environment=dict(VIVE_LOOP_PROFILE=None, child_RUSTUP_AUTO_INSTALL='0'),
                fixture_corrections=e.decode(e.frozen(e.CORRECTIONS)))
    base = {path: [dict(path='.', resolved='$VIVE_ROOT/' + path, kind='regular-file', mode='0644', hex=e.frozen(path).encode().hex())]
            for path in (e.HOST, e.PROVIDER)}
    data['base_protection'] = base
    artifacts = {}
    for spec in ACTORS:
        kind = spec['kind']; history = HISTORIES.get(spec.get('history')); answer = None; text = ''
        if kind == 'lean-version': text = 'Lean (version synthetic)\n'
        elif kind == 'rustc-version': text = 'rustc synthetic\nhost: ' + TOOLS['target'] + '\n'
        elif kind == 'rustc-cfg': text = 'target_pointer_width="64"\n'
        elif kind == 'core-admit': text = 'checked synthetic\n'
        elif kind == 'snapshot': answer = dict(version=1, entry=spec['provider_entry'], sources=spec['closure'], interface=interface(reordered=spec['reordered']))
        elif kind == 'check': answer = dict(status='checked', profile='scalar-0-readonly-host', functions=2 if history['edit_file'] == 'source.vive' else 4, core_admission='not-run')
        elif kind == 'api': answer = e.api(history, SOURCE, only=spec['only'], reordered=spec['reordered'])
        elif kind in ('inspect', 'direct-inspect'):
            answer = dict(entry=spec['selected'], revision=e.bound_revision(spec['source_files'], spec['target_file'], spec['provider_entry'], spec['closure'], BASIS),
                provider_revision=e.provider_revision(spec['provider_entry'], spec['closure'], BASIS), body=e.body(history, spec['source_files'], spec['selected']),
                profile='scalar-0-readonly-host', validation='surface-check-passed', revision_scope='surface-source-graph-and-core-provider-closure',
                core_admission='not-run', experiment='provider-bound-edit-v1')
            if kind == 'direct-inspect': answer.update(context_status='checked-signatures', context=context(spec, direct=True))
        elif kind == 'context': answer = context(spec)
        elif kind == 'apply-success': answer = dict(status='applied', revision=spec['next_revision'], provider_revision=spec['provider_revision'],
                validation='surface-check-passed', profile='scalar-0-readonly-host', durability='fsync-completed')
        elif kind in ('apply-stale', 'apply-invalid', 'provider-free-refusal'):
            answer = dict(status='rejected', code='E_STALE') if kind == 'apply-stale' else dict(status='rejected', diagnostic=dict(code='S_VIEW' if kind == 'apply-invalid' else 'S_LIBRARY'))
        elif kind == 'provider-free-inspect': answer = dict(validation='surface-check-failed', diagnostic=dict(code='S_LIBRARY'), core_admission='not-run',
                revision=e.source_revision(PLAN['histories'][0]['files']), body=PLAN['histories'][0]['original_body'])
        else:
            item = spec['unit']; directory = '$RUN_ROOT/units/' + item['id']
            if kind == 'emit':
                artifact = dict(id=item['id'], core='# Artificial Core: not executed. ' + item['id'] + '\n',
                                map=dict(source='source.vive', mappings=[dict(core_line=1, line=1, column=1)]))
                artifacts[item['id']] = artifact; data['artifacts'].append(artifact)
            else: artifact = artifacts[item['id']]
            if kind == 'unit-snapshot':
                answer = dict(version=1, entry=directory + '/generated.vive', sources=[[directory + '/generated.vive', artifact['core']], *spec['closure']], interface=interface(item))
                artifact['snapshot'] = answer
            elif kind == 'reference':
                answer = e.reference_expected(item); artifact.update(inputs=e.runtime.reference_inputs(item), reference=answer)
            elif kind == 'rust-export':
                text = '// Artificial Rust: not compiled.\n'; artifact.update(rust=text, observer=e.runtime.render_observer(item))
            elif kind == 'native': answer = e.native_expected(spec['row'])
            elif kind == 'rust-build': data['cleanup'].append(dict(path=spec['argv'][-1], removed=True, active_consumers=[], recovered_allocated_bytes=0))
        if answer is not None: text = json.dumps(answer)
        data['commands'].append(dict(label=spec['label'], argv=spec['argv'], cwd=spec['cwd'], returncode=spec['code'],
            stdout=text if spec['code'] == 0 else '', stderr=text if spec['code'] else '', request=spec['request'],
            protected_before=dict(fixtures=e.tree(spec['before'], BASIS), base=deepcopy(base)),
            protected_after=dict(fixtures=e.tree(spec['after'], BASIS), base=deepcopy(base))))
    for i, (argv, stdout) in enumerate(e.git_obligations(data, 204)):
        data['git_commands'].append(dict(label='git-' + str(i), argv=['git', *argv], cwd='$VIVE_ROOT', returncode=0, stdout=stdout, stderr=''))
    return data


def synthetic_git(*argv):
    if argv[:2] == ('rev-parse', '--verify'):
        revision = argv[2].removesuffix('^{commit}')
        if revision in (REVISION, BUILD): return revision + '\n'
    if argv == ('diff', BUILD, REVISION, '--', 'core'): return ''
    if argv[0] == 'rev-parse' and argv[1].startswith(REVISION + ':'): return OBJECTS[argv[1].split(':', 1)[1]] + '\n'
    raise ValueError('unknown synthetic Git evidence')


class HostToolsReceiver(unittest.TestCase):
    @classmethod
    def setUpClass(cls): cls.receipt = synthetic_receipt()

    def validate(self, data):
        with patch.object(e.runtime, 'git_read', side_effect=synthetic_git):
            return e.validate_report(data, PLAN, SOURCE, BEHAVIOR, PROVIDERS)

    def test_complete_synthetic_program_has_exact_actor_and_runtime_counts(self):
        self.assertEqual(self.validate(self.receipt), dict(commands=204, units=8, Reference=24, builds=16, native=48, stale=6, invalid=2, schema=1, provider_free=3))
        self.assertEqual((len(self.receipt['commands']), len(self.receipt['git_commands'])), (204, 851))

    def test_symbolic_import_localization_preserves_repository_targets(self):
        import posixpath
        for relative in ('.local/short', '.local/object-model-research/deeper/run'):
            name = 'example/core/provider.vive'
            target = 'surface/tests/host-ordering/provider.vive'
            text = e.localize_imports('import $VIVE_ROOT/' + target + '\n', name, relative)
            source = '/vive/' + relative + '/fixtures/' + name
            actual = posixpath.normpath(posixpath.join(posixpath.dirname(source), text.strip().removeprefix('import ')))
            self.assertEqual(actual, '/vive/' + target)
            self.assertEqual(e.localize_imports(text, name, relative), text)
        for target in ('/absolute.vive', '../escape.vive', 'x/./ambiguous.vive', 'has space.vive'):
            with self.subTest(target=target), self.assertRaises(ValueError):
                e.localize_imports('import $VIVE_ROOT/' + target + '\n', 'x/core/provider.vive', '.local/run')

    def test_git_blob_matches_existing_protocol_known_empty_object(self):
        self.assertEqual(e.blob(''), 'e69de29bb2d1d6434b8b29ae775ad8c2e48c5391')
        h = PLAN['histories'][0]
        self.assertNotEqual(e.source_revision(e.source_files(h, 'original')), e.source_revision(e.source_files(h, 'edited')))

    def test_original_and_edited_answers_are_the_authored_packet_literals(self):
        original = e.unit(PLAN['histories'][0], 'original', 'inline', BEHAVIOR, PROVIDERS)
        edited = e.unit(PLAN['histories'][0], 'edited', 'inline', BEHAVIOR, PROVIDERS)
        self.assertEqual([r['words'] for r in e.reference_expected(original)], [[0, 7], [1, 0], [1, 1]])
        self.assertEqual([r['words'] for r in e.reference_expected(edited)], [[1, 2], [1, 2], [1, 2]])
        imported = e.unit(PLAN['histories'][1], 'edited', 'shared', BEHAVIOR, PROVIDERS)
        self.assertEqual([e.native_expected(row)['words'] for row in imported['rows']], [[1, 0], [1, 0], [1, 0]])

    def test_missing_duplicate_or_failed_actors_never_qualify(self):
        for kind in ('missing', 'duplicate', 'failed', 'interrupted', 'stream', 'argv'):
            data = deepcopy(self.receipt)
            if kind == 'missing': data['commands'].pop()
            elif kind == 'duplicate': data['commands'].append(deepcopy(data['commands'][0]))
            elif kind == 'failed': data['commands'][-1]['returncode'] = 3
            elif kind == 'interrupted': data['commands'][-1]['outcome'] = 'TimeoutExpired'
            elif kind == 'stream': data['commands'][-1]['stderr'] = None
            else: data['commands'][-1]['argv'][-1] = 'unknown'
            with self.subTest(kind=kind), self.assertRaises(ValueError): self.validate(data)

    def test_source_only_and_provider_bound_revision_changes_are_not_interchangeable(self):
        for kind in ('source', 'provider', 'combined', 'basis'):
            data = deepcopy(self.receipt)
            label = 'private-provider-body-revision-after-context' if kind == 'source' else 'private-provider-body-revision-after-inspect'
            row = next(c for c in data['commands'] if c['label'] == label)
            if kind == 'basis': data['revision_path_basis']['artifacts'][-1] = 'other-run'
            else:
                answer = json.loads(row['stdout']); answer['provider_revision' if kind == 'provider' else 'revision'] = '0' * 40
                row['stdout'] = json.dumps(answer)
            with self.subTest(kind=kind), self.assertRaises(ValueError): self.validate(data)

    def test_wrong_stale_invalid_or_provider_free_diagnostic_fails(self):
        for kind in ('apply-stale', 'apply-invalid', 'provider-free-refusal'):
            data = deepcopy(self.receipt); spec = next(a for a in ACTORS if a['kind'] == kind)
            row = next(c for c in data['commands'] if c['label'] == spec['label'])
            answer = json.loads(row['stderr'])
            if kind == 'apply-stale': answer['code'] = 'S_VIEW'
            else: answer['diagnostic']['code'] = 'E_STALE'
            row['stderr'] = json.dumps(answer)
            with self.subTest(kind=kind), self.assertRaises(ValueError): self.validate(data)

    def test_only_selected_body_may_change_and_refusals_preserve_modes_links_and_originals(self):
        for kind in ('body', 'mode', 'link', 'original', 'residue'):
            data = deepcopy(self.receipt); row = next(c for c in data['commands'] if c['label'] == 'equal-import-target-retarget-stale')
            tree = row['protected_after']['fixtures']
            if kind == 'body': next(x for x in tree if x['path'].endswith('/source.vive'))['hex'] = '00'
            elif kind == 'mode': next(x for x in tree if x['kind'] == 'regular-file')['mode'] = '0600'
            elif kind == 'link': next(x for x in tree if x['kind'] == 'symlink')['target'] = 'first.vive'
            elif kind == 'original': tree[:] = [x for x in tree if not x['path'].endswith('/first.vive')]
            else: tree.append(dict(path='.source.vive.edit-leftover', kind='regular-file', mode='0640', hex='00', resolved='$RUN_ROOT/fixtures/.source.vive.edit-leftover'))
            with self.subTest(kind=kind), self.assertRaises(ValueError): self.validate(data)

    def test_selected_full_and_auto_context_scopes_are_checked(self):
        for kind in ('selected', 'full', 'auto', 'callee'):
            data = deepcopy(self.receipt)
            label = ('imported-helper-body-edit-original-only-structured' if kind == 'selected' else
                     'imported-helper-body-edit-original-only-source' if kind == 'full' else
                     'imported-helper-body-edit-original-context-auto' if kind == 'auto' else 'direct-error-body-edit-original-context-structured')
            row = next(c for c in data['commands'] if c['label'] == label); answer = json.loads(row['stdout'])
            if kind == 'selected': answer['hosts'] = SOURCE['host_schema']
            elif kind == 'full': answer['hosts'] = SOURCE['host_schema'][:2]
            elif kind == 'auto': answer['files'] = {}
            else: answer['functions']['first_desc7']['parameters'] = []
            row['stdout'] = json.dumps(answer)
            with self.subTest(kind=kind), self.assertRaises(ValueError): self.validate(data)

    def test_correlated_wrong_runtime_answers_cannot_replace_packet_literals(self):
        for kind in ('reference', 'native'):
            data = deepcopy(self.receipt); spec = next(a for a in ACTORS if a['kind'] == kind and '/edited/' in a['label'])
            row = next(c for c in data['commands'] if c['label'] == spec['label']); answer = json.loads(row['stdout'])
            if kind == 'reference':
                answer[0]['words'] = [0, 7]
                next(a for a in data['artifacts'] if a['id'] == spec['unit']['id'])['reference'] = answer
            else: answer['words'] = [0, 7]
            row['stdout'] = json.dumps(answer)
            with self.subTest(kind=kind), self.assertRaises(ValueError): self.validate(data)

    def test_provider_snapshot_and_schema_API_are_bound_to_exact_ordered_sources(self):
        for kind in ('source', 'fields', 'api'):
            data = deepcopy(self.receipt)
            label = 'nested-public-field-order-after-api' if kind == 'api' else 'private-provider-body-revision-after-snapshot'
            row = next(c for c in data['commands'] if c['label'] == label); answer = json.loads(row['stdout'])
            if kind == 'source': answer['sources'][0][1] += '# changed\n'
            elif kind == 'fields': answer['interface']['nominals'][1]['fields'].reverse()
            else: answer['hosts'][1]['fields'].reverse()
            row['stdout'] = json.dumps(answer)
            with self.subTest(kind=kind), self.assertRaises(ValueError): self.validate(data)

    def test_artifacts_requests_guards_and_cleanup_must_be_complete(self):
        for kind in ('artifact', 'request', 'guard', 'scope', 'cleanup', 'count', 'verified', 'environment'):
            data = deepcopy(self.receipt)
            if kind == 'artifact': data['artifacts'].pop()
            elif kind == 'request': next(c for c in data['commands'] if c['request'] is not None)['request'] = 'wrong body'
            elif kind == 'guard': data['git_commands'].pop()
            elif kind == 'scope': data['git_commands'][3]['argv'][-1] = 'surface/tests/host-ordering'
            elif kind == 'cleanup': data['cleanup'][0]['active_consumers'] = [123]
            elif kind == 'verified': data['artifacts_verified'] = False
            elif kind == 'environment': data['environment']['VIVE_LOOP_PROFILE'] = '/tmp/profile'
            else: data['coverage']['native_observations'] = 47
            with self.subTest(kind=kind), self.assertRaises(ValueError): self.validate(data)

    def test_failed_status_unknown_path_bases_and_duplicate_JSON_never_qualify(self):
        for kind in ('failed', 'basis', 'pin'):
            data = deepcopy(self.receipt)
            if kind == 'failed': data['status'] = 'failed'
            elif kind == 'basis': data['revision_path_basis']['repository'].append('..')
            else: data['source_revision'] = 'HEAD'
            with self.subTest(kind=kind), self.assertRaises(ValueError): self.validate(data)
        with self.assertRaises(ValueError): e.decode('{"revision":1,"revision":2}')


if __name__ == '__main__': unittest.main()
