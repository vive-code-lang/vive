"""Synthetic receiver checks; these do not execute or qualify the language."""
from collections import Counter
from copy import deepcopy
from importlib import import_module
import io
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

e = import_module('surface.tests.count-iteration.runtime')
FROZEN = e.contracts()
REVISION, BUILD = 'a' * 40, 'b' * 40
TOOLS = dict(python='/synthetic/python', lake='/synthetic/lake', rustc='/synthetic/rustc',
             target='x86_64-unknown-linux-gnu')
RELATIVE = '.local/object-model-research/synthetic-count-iteration'
OBJECTS = {path: format(index + 1, '040x') for index, path in enumerate(e.DEPENDENCIES)
           if path not in e.INITIALIZERS}
REAL_GIT = e.git_read


def interface(item):
    types = ([dict(kind='host-record', name='Order')] if item['host'] else
             [dict(kind='word')] * len(item['rows'][0]['inputs']))
    formals = [dict(name='input' + str(i), ty=ty, entry=True, ok=True, err=True,
                    **({'valueInput': True} if item['host'] or item['style'] == 'inline' else {}))
               for i, ty in enumerate(types)]
    formals += [dict(name='output' + str(i), ty=dict(kind='word'), entry=False,
                     ok=True, err=False) for i in range(item['outputs'])]
    return dict(procedures=[dict(name=e.SYMBOL, params=[], keyParams=[], orderParams=[], formals=formals)],
                nominals=[dict(row, hostView=True) for row in e.native.HOST_SCHEMA] if item['host'] else [])


def synthetic_git(*argv):
    if argv == ('diff', BUILD, REVISION, '--', 'core'):
        return ''
    if argv[0] == 'rev-parse' and argv[1].startswith(REVISION + ':'):
        return ''.join(OBJECTS[name.split(':', 1)[1]] + '\n' for name in argv[1:])
    return REAL_GIT(*argv)


def transcript():
    """Artificial streams test bookkeeping, never compiled behavior."""
    data = dict(format='surface-count-iteration-runtime-1', status=e.PASSED,
        source_revision=REVISION, core_tools_built_from=BUILD, source_objects=deepcopy(OBJECTS),
        artifacts_relative=RELATIVE, contracts=deepcopy(FROZEN), tools=deepcopy(TOOLS),
        freezes=[dict(path=path, revision=pin) for path, pin in e.FREEZES.items()],
        environment=dict(VIVE_LOOP_PROFILE=None, **e.NATIVE_ENV),
        source_execution=True, reference_execution=True, native_execution=True,
        commands=[], git_commands=[], artifacts=[], files=[], cleanup=[], failures=[],
        remaining_outputs=[], recovered_bytes=0, recovered_allocated_bytes=0,
        coverage=dict(contexts=18, units=40, distinct_histories=60, Reference=240,
                      scalar_Reference_processes=228, host_Reference_processes=8,
                      native=480, builds=80, refusals=37, actors=1064))
    data['fixtures'] = e.provider_files(FROZEN, RELATIVE)
    for provider in data['fixtures']:
        data['files'].append(dict(path=provider['path'], text=provider['text'], mode='0644'))
    for context in e.contexts(FROZEN):
        for name, text in context['files'].items():
            data['files'].append(dict(path='$RUN_ROOT/sources/' + context['id'] + '/' + name,
                                      text=text, mode='0644'))
    for row in e.refusals(FROZEN):
        for name, text in row['files'].items():
            data['files'].append(dict(path='$RUN_ROOT/refusals/' + row['id'] + '/' + name,
                                      text=text, mode='0644'))
    artifacts = {}

    def guard():
        data['git_commands'].extend([
            dict(argv=['git', 'rev-parse', 'HEAD'], cwd='$VIVE_ROOT', returncode=0, stdout=REVISION + '\n', stderr=''),
            dict(argv=['git', 'status', '--porcelain', '--', *e.DEPENDENCIES], cwd='$VIVE_ROOT',
                 returncode=0, stdout='', stderr='')])
        return len(data['git_commands'])

    for spec in e.obligations(TOOLS, FROZEN):
        kind, item, text, stderr, code = spec['kind'], spec.get('unit'), '', '', 0
        before = guard()
        if kind == 'lean':
            text = 'Lean (version synthetic)\n'
        elif kind == 'rust-version':
            text = 'rustc synthetic\nhost: ' + TOOLS['target'] + '\n'
        elif kind == 'rust-cfg':
            text = 'target_pointer_width="64"\n'
        elif kind == 'admit':
            text = 'checked synthetic\n'
        elif kind == 'check':
            text = json.dumps(dict(status='checked', profile='scalar-0-readonly-host' if spec['context']['host']
                                    else 'scalar-0', core_admission='not-run', functions=1))
        elif kind == 'api':
            if spec['context']['program'] == 'main':
                answer = (FROZEN['packet']['public_contract']['selected_legacy_APIs'][spec['entry']]
                          if spec.get('entry') else FROZEN['packet']['public_contract']['full_legacy_API'])
            else:
                answer = dict(module=spec['context']['program'], selected=spec.get('entry'))
            text = json.dumps(answer)
        elif kind == 'provider':
            provider = next(p for p in data['fixtures'] if p['id'] == spec['provider'])
            text = json.dumps(dict(version=1, entry=provider['path'], interface={},
                                   sources=e.provider_sources(FROZEN, data['fixtures'], spec['provider'])))
        elif kind == 'refusal':
            code = 2
            expected = spec['refusal']['expected']['code']
            if spec['refusal']['id'] == 'raw-profile':
                text = expected + '\n'
            else:
                stderr = json.dumps(dict(diagnostic=dict(code=expected)))
        elif item:
            prefix = '$RUN_ROOT/' + item['id'] + '/'
            if kind == 'emit':
                artifact = dict(id=item['id'], core='# Synthetic fixture, not compiled\n',
                                map=dict(source='source.vive', mappings=[]))
                artifacts[item['id']] = artifact; data['artifacts'].append(artifact)
                data['files'].extend([dict(path=prefix + 'generated.vive', text=artifact['core'], mode='0644'),
                    dict(path=prefix + 'source-map.json', text=json.dumps(artifact['map']), mode='0644')])
            else:
                artifact = artifacts[item['id']]
            if kind == 'snapshot':
                sources = [[prefix + 'generated.vive', artifact['core']]]
                if item['host']:
                    sources.extend(e.provider_sources(FROZEN, data['fixtures'], item['provider']))
                text = json.dumps(dict(version=1, entry=prefix + 'generated.vive',
                    sources=sources, interface=interface(item)))
            elif kind == 'reference':
                text = json.dumps(e.reference_expected(item))
            elif kind == 'reference-word':
                text = json.dumps(e.reference_word_expected(spec['row']))
            if spec.get('prepare_tape'):
                data['files'].append(dict(path=prefix + 'inputs.json', text=json.dumps(e.reference_inputs(item)), mode='0644'))
            if kind == 'export':
                text = '// Synthetic fixture, not compiled\npub fn evaluate() {}\n'
                artifact.update(rust=text, observer=e.render_observer(item))
                data['files'].extend([dict(path=prefix + 'generated.rs', text=text, mode='0644'),
                    dict(path=prefix + 'observer.rs', text=artifact['observer'], mode='0644')])
            elif kind == 'native':
                text = json.dumps(e.native_expected(spec['row']))
                if spec['retire_after']:
                    data['cleanup'].append(dict(path=spec['argv'][0], after_label=spec['label'],
                        active_consumers=[], removed=True, absent_after=True,
                        recovered_bytes=0, recovered_allocated_bytes=0))
        data['commands'].append(dict(label=spec['label'], argv=spec['argv'], cwd=spec['cwd'],
            returncode=code, stdout=text, stderr=stderr, guard_before=before, guard_after=guard()))
    return data


class CountIterationRuntime(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.receipt = transcript()

    def validate(self, data):
        with patch.object(e, 'git_read', side_effect=synthetic_git):
            return e.validate_report(data, FROZEN)

    def refused(self, mutate, pattern=None):
        data = deepcopy(self.receipt); mutate(data)
        with self.assertRaises((ValueError, KeyError), msg=pattern):
            self.validate(data)

    def test_exact_synthetic_cohort_and_no_skipped_phase(self):
        self.assertEqual(self.validate(self.receipt), self.receipt['coverage'])
        specs = e.obligations(TOOLS, FROZEN)
        self.assertEqual(Counter(s['kind'] for s in specs), dict(lean=1, **{'rust-version':1, 'rust-cfg':1},
            admit=46, provider=6, check=18, api=38, emit=40, snapshot=40, reference=8,
            export=40, build=80, native=480, refusal=37, **{'reference-word':228}))
        self.assertEqual(sum(s.get('retire_after', False) for s in specs), 80)

    def test_explicit_correction_preserves_original_predictions(self):
        contexts = e.contexts(FROZEN)
        corrected = next(c for c in contexts if c['id'] == 'endpoint-guards-before-first-return-candidate')
        self.assertEqual([r['id'] for r in corrected['rows']],
            ['add-empty', 'add-one', 'add-overflow-before-return', 'subtract-empty',
             'subtract-positive', 'subtract-underflow-before-return'])
        self.assertEqual(len(FROZEN['correction']['deferred_original_division_rows']), 3)
        self.assertEqual(sum(len(c['rows']) for c in contexts), 120)
        self.assertEqual(len(e.refusals(FROZEN)), 37)

    def test_reviewed_resource_dependency_preserves_every_body(self):
        dependency = FROZEN['resource_dependency']['dependency']
        before = REAL_GIT('show', dependency['original_revision'] + ':' + dependency['path'])
        after = REAL_GIT('show', dependency['reviewed_revision'] + ':' + dependency['path'])
        self.assertTrue(before.startswith('import storage\n\n'))
        self.assertEqual(before[len('import storage\n\n'):], after)
        sources = e.provider_sources(FROZEN, self.receipt['fixtures'], 'resource')
        self.assertEqual(sources[-1], ['$VIVE_ROOT/' + dependency['path'], after])

    def test_observers_use_input_values_without_embedding_answers(self):
        for item in e.units(FROZEN):
            changed = deepcopy(item)
            for row in changed['rows']:
                row['expected'] = dict(ok=False, words=[], fault='not an input')
            self.assertEqual(e.render_observer(item), e.render_observer(changed))
            self.assertNotIn('@', e.render_observer(item))
        no_args = next(i for i in e.units(FROZEN) if i['id'] == 'body-derived-domain-candidate-run-inline')
        text = e.render_observer(no_args)
        self.assertIn('fn input(selected: usize) -> ()', text)
        self.assertIn('let evaluate: fn() -> Option<u64> = generated::evaluate;', text)

    def test_host_diagnostic_keeps_real_empty_lookup_and_fresh_word_abi(self):
        items = e.units(FROZEN)
        lying = next(i for i in items if i['id'] == 'host-count-two-on-empty-candidate-run-inline')
        self.assertEqual(e.reference_inputs(lying)[0]['inputs'][0],
                         dict(kind='record', name='Order', fields=[dict(kind='slice', items=[])]))
        self.assertEqual(e.native_expected(lying['rows'][0])['words'], [0,0])
        e.check_declaration(interface(lying), lying)
        data = interface(lying); data['procedures'][0]['formals'][-1]['err'] = True
        with self.assertRaises(ValueError):
            e.check_declaration(data, lying)

    def test_shared_scalar_formals_are_ordinary_live_words(self):
        units = e.units(FROZEN)
        shared = next(i for i in units if i['id'] == 'main-candidate-run-shared')
        inline = next(i for i in units if i['id'] == 'main-candidate-run-inline')
        shared_interface = interface(shared)
        self.assertTrue(all('valueInput' not in formal
                            for formal in shared_interface['procedures'][0]['formals'][:4]))
        e.check_declaration(shared_interface, shared)
        explicit_false = deepcopy(shared_interface)
        explicit_false['procedures'][0]['formals'][0]['valueInput'] = False
        e.check_declaration(explicit_false, shared)
        with self.assertRaises(ValueError):
            e.check_declaration(shared_interface, inline)
        with self.assertRaises(ValueError):
            e.check_declaration(interface(inline), shared)
        for host in (i for i in units if i['host']):
            data = interface(host)
            data['procedures'][0]['formals'][0].pop('valueInput')
            with self.assertRaises(ValueError):
                e.check_declaration(data, host)

    def test_scalar_reference_uses_compiled_cli_without_fabricated_counters(self):
        specs = e.obligations(TOOLS, FROZEN)
        scalar = [s for s in specs if s['kind'] == 'reference-word']
        host = [s for s in specs if s['kind'] == 'reference']
        self.assertEqual(len(scalar), 228)
        self.assertEqual(len(host), 8)
        self.assertEqual(sum(s.get('prepare_tape', False) for s in specs), 40)
        for spec in scalar:
            self.assertEqual(spec['argv'][:2], ['$VIVE_ROOT/core/.lake/build/bin/vive', 'run'])
            self.assertEqual(spec['argv'][3:], [e.SYMBOL, *map(str, spec['row']['inputs'])])
            self.assertEqual(spec['timeout'], 180)
            self.assertEqual(set(e.reference_word_expected(spec['row'])), {'status', 'result'})
        for spec in host:
            self.assertTrue(spec['unit']['host'])
            self.assertIn('$VIVE_ROOT/surface/tests/host-ordering/HostReference.lean', spec['argv'])
        with self.assertRaises(ValueError):
            e.reference_expected(scalar[0]['unit'])
        trap = next(s for s in scalar if s['row']['expected']['ok'] is False)
        self.assertEqual(e.reference_word_expected(trap['row']), dict(status='err', result=None))
        index = next(i for i,s in enumerate(specs) if s['kind'] == 'reference-word')
        self.refused(lambda d: d['commands'][index].__setitem__('stdout',
            json.dumps(dict(status='ok', result=0, allocations=0))))
        self.refused(lambda d: d['commands'][index].__setitem__('returncode',1))

    def test_changed_stream_status_or_actor_plan_is_rejected(self):
        for field, value in [('returncode',1), ('stderr','warning'), ('argv',['wrong'])]:
            with self.subTest(field=field):
                self.refused(lambda d, f=field, v=value: d['commands'][0].__setitem__(f,v))
        self.refused(lambda d: d['commands'].pop())
        self.refused(lambda d: d.__setitem__('native_execution', False))
        self.refused(lambda d: d['coverage'].__setitem__('Reference', 0))

    def test_frozen_answers_apis_refusals_and_guards_are_not_recalibrated(self):
        def stream(data, kind, value):
            index = next(i for i,s in enumerate(e.obligations(TOOLS,FROZEN)) if s['kind']==kind)
            data['commands'][index]['stdout'] = value
        self.refused(lambda d: stream(d,'reference','[]'))
        self.refused(lambda d: stream(d,'native','{}'))
        self.refused(lambda d: stream(d,'api','{}'))
        self.refused(lambda d: d['commands'][-2].__setitem__('guard_after',0))
        self.refused(lambda d: d['git_commands'][0].__setitem__('stdout','c'*40))
        index=next(i for i,s in enumerate(e.obligations(TOOLS,FROZEN)) if s['kind']=='refusal')
        self.refused(lambda d: d['commands'][index].__setitem__('stderr',json.dumps(dict(diagnostic=dict(code='S_OTHER')))))

    def test_source_native_file_and_retirement_provenance_is_required(self):
        self.refused(lambda d: d['files'][0].__setitem__('text','changed provider'))
        self.refused(lambda d: d['files'].append(deepcopy(d['files'][0])))
        self.refused(lambda d: d['source_objects'].__setitem__('core','0'*40))
        self.refused(lambda d: d['cleanup'][0].__setitem__('active_consumers',[123]))
        self.refused(lambda d: d['cleanup'][0].__setitem__('removed',False))
        self.refused(lambda d: d.__setitem__('recovered_allocated_bytes',1))
        self.refused(lambda d: d['environment'].__setitem__('RUST_MIN_STACK', None))
        self.refused(lambda d: d['environment'].__setitem__('RUST_MIN_STACK', '33554432'))

    def test_snapshot_dependencies_and_guard_directories_are_bound(self):
        def change(data, host, edit):
            specs = e.obligations(TOOLS, FROZEN)
            index = next(i for i, spec in enumerate(specs)
                         if spec['kind'] == 'snapshot' and spec['unit']['host'] is host)
            value = json.loads(data['commands'][index]['stdout']); edit(value)
            data['commands'][index]['stdout'] = json.dumps(value)
        self.refused(lambda d: change(d, True, lambda v: v['sources'].pop()))
        self.refused(lambda d: change(d, True, lambda v: v['sources'][1].__setitem__(1, 'changed provider')))
        self.refused(lambda d: change(d, False, lambda v: v['sources'].append(['extra', 'extra'])))
        self.refused(lambda d: d['git_commands'][0].__setitem__('cwd', '/another-repository'))
        self.refused(lambda d: d['git_commands'][1].__setitem__('cwd', '/another-repository'))

    def test_malformed_revision_refuses_before_creating_output(self):
        with tempfile.TemporaryDirectory(dir=e.ROOT / '.local') as parent:
            out = Path(parent) / 'never-created'
            with self.assertRaises(ValueError):
                e.main(['--artifacts',str(out),'--source-revision','short',
                        '--core-tools-built-from',BUILD,'--lake','/none'])
            self.assertFalse(out.exists())


if __name__ == '__main__':
    unittest.main()
