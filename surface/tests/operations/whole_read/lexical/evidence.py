"""Validate every selected lexical-plan command against frozen frame observations."""
import json
import re

from surface.tests.operations.retire.evidence import commands, passed
from surface.tests.retained_evidence.core_source import admitted
from .check import ROOT, HERE, PROFILES, ENVIRONMENT, expected_rows


def source_contract(contract, query, maps, source, *, public_source=False):
    corpus = json.loads((HERE / 'source/cases.json').read_text())
    boundary = json.loads((HERE / 'source/boundary.json').read_text())['formals']
    assert contract['public'] is False
    if public_source:
        assert 'experimental' not in contract and contract['source_form'] == 'lexical continuation'
        assert contract['limits'] == 'One private standalone unit; no stored outcome, provider-behavior freshness or host grant.'
    else:
        assert contract['experimental'] is True and contract['source_form'] == 'explicit-input lexical control'
    assert contract['source_target'] == 'core.target_first' and contract['bound_literals'] == {'value': 0}
    assert contract['extra_inputs'] == [dict(name='ack', operation='late_ack', formal='notice', anchor='slot')]
    assert contract['roles'] == boundary and contract['result_fields'] == corpus['expected']['result_fields']
    assert contract['ordinary_exits'] == {e: corpus['expected'][e] for e in ('ok', 'err')}
    operations = ['target_first', 'late_ack', 'recycle', 'on_ready', 'on_retired', 'on_late', 'on_pending']
    paths = [[], ['ok', 0], ['ok', 0, 'ok', 0], ['ok', 0, 'ok', 0, 'ok', 0],
             ['ok', 0, 'ok', 0, 'err', 0], ['ok', 0, 'err', 0], ['err', 0]]
    states = [(['slot', 'ack', 'data', 'late'], ['slot', 'ack', 'both']),
              (['slot', 'data', 'done'], ['slot', 'data', 'late']),
              (['slot', 'data', 'next'], ['slot', 'data'])]
    states += [(['slot', 'identity', 'kind', 'payload', 'receipt'], ['slot'])] * 4
    assert [d['operation'] for d in contract['resolved_calls']] == operations
    for index, dependency in enumerate(contract['resolved_calls']):
        assert dependency['path'] == paths[index]
        assert dependency['bound_literals'] == ({'value': 0} if index == 0 else {})
        assert dependency['ambient_before'] == (['ack'] if index == 0 else ['data'] if index in (1, 2) else [])
        assert dependency['ordinary_exits'] == {e: sorted(s) for e, s in zip(('ok', 'err'), states[index])}
        formals = next(p['formals'] for p in query['procedures'] if p['name'] == operations[index])
        bindings = dependency['bindings']; assert len(bindings) == len(formals)
        for binding, formal in zip(bindings, formals):
            assert binding['formal'] == formal['name']
            assert binding['actual'] == ('ack' if index == 1 and formal['name'] == 'notice' else formal['name'])
            assert binding['core_type'] == dict(slot='slice<word>', both='Read<Both>', data='buffer<word>',
                late='LateAck', done='Settled', next='Ready', ack='Receipt<Ack>',
                notice='Receipt<Target>' if index == 0 else 'Receipt<Ack>').get(formal['name'], 'word')
            for edge in ('entry', 'ok', 'err'): assert binding[edge] == formal[edge]
            assert binding['anchor'] == formal['loanFrom']
    assert [m['core_line'] for m in maps] == list(range(4, 39))
    text = (HERE / 'source' / (source + '.vive')).read_text()
    for item in maps:
        assert item['source'] == 'candidate.vive'
        assert 0 < item['line'] <= len(text.splitlines())
        assert 0 < item['column'] <= len(text.splitlines()[item['line'] - 1])


def validate(record, *, source=None, compact_core=False, module_source=False, public_source=False):
    assert record['status'] == 'passed' and record['working_changes'] == []
    assert re.fullmatch('[0-9a-f]{40}', record['source_revision'])
    assert record['source_revision'] == record['core_tools_built_from']
    if compact_core:
        assert source is None and record['route'] == 'compact fixed-zero Core control'
        assert record['contracts'] == {} and 'source_kind' not in record and 'source_maps' not in record
        assert record['direct_entry'] is True
    elif source is None:
        assert record['route'] == 'internal explicit-input plan; not public Surface source'
        assert 'source_kind' not in record and 'source_maps' not in record
    else:
        assert source in ('selector', 'explicit-exits') and record['source_kind'] == source
        assert record['route'] == ('normal public CLI' if public_source else
                                   'opt-in module graph; default CLI remains closed' if module_source
                                   else 'isolated parsed lexical source; not public Surface source')
    if module_source or public_source:
        assert source is not None and not compact_core
        assert record['module_profile'] == ('private-lexical-operation-continuation' if public_source
                                            else 'experimental-private-lexical-continuation')
        snapshot = record['module_snapshot']
        assert snapshot['api']['functions'] == {} and snapshot['api']['module'] == 'lexical'
        assert set(snapshot['contexts']) == {'structured', 'source', 'auto'}
        for mode, context in snapshot['contexts'].items():
            item = context.get('functions', context.get('operation_contracts'))['finish']
            text = (HERE / 'source' / (source + '.vive')).read_text()
            extra = {}
            if record.get('context_locations'):
                assert record['context_locations'] is True
                def at(spelling):
                    assert text.count(spelling) == 1
                    prefix = text[:text.index(spelling)]
                    return dict(line=prefix.count('\n') + 1, column=len(prefix.rsplit('\n', 1)[-1]) + 1,
                                source='candidate.vive')
                extra['locations'] = dict(inputs=[dict(name='ack', **at('ack:'))], calls=[
                    dict(path=d['path'], operation=d['operation'],
                         **at(('core.' if not d['path'] else '') + d['operation'] + '('))
                    for d in record['contracts']['baseline']['resolved_calls']])
            assert item == dict(record['contracts']['baseline'], body='private lexical operation continuations',
                                declaration=text.split(';', 1)[1].strip(), **extra)
            assert context['boundaries']['core_admission'] == 'not-run'
            assert 'libraries unbound' in context['boundaries']['revision']
            assert re.fullmatch('[0-9a-f]{40}', context['revision'])
            if mode == 'source':
                assert context['files'] == {'candidate.vive': (HERE / 'source' / (source + '.vive')).read_text()}
    assert record['public_admission'] is public_source and record['physical_adapter'] is False
    if record.get('direct_entry'):
        assert (source is not None or compact_core) and record['direct_entry'] is True
        assert record['core_control'] == 'surface/tests/operations/whole_read/lexical/direct/finish.vive'
        if source is not None: assert record['entry_layout'] == 'colocated private client and test probe'
    corpus = json.loads((HERE / 'cases.json').read_text())
    base = json.loads((ROOT / 'docs/research/results/core-read-continuations-replayed.json').read_text())['runs'][0]
    assert record['variants'] == corpus['receiver_variants'] and record['limits'] == corpus['limits']
    assert record['environment'] == ENVIRONMENT
    receipts = commands(record, 'label'); wanted = set()

    def row(label, argv, expected=0):
        wanted.add(label); value = receipts[label]
        if expected == 0: passed(value)
        else: assert value['exit_code'] == expected and not value['stdout'] and value['stderr']
        assert value['argv'] == argv
        return value

    assert 'clang version 18' in row('clang-version', ['clang-18', '--version'])['stdout'].lower()
    baseline_query = None
    for variant in [dict(id='hand-core', handler_refuses=None), *corpus['receiver_variants']]:
        key = variant['id']; directory = '$RUNS/' + key
        if key != 'hand-core' and not compact_core:
            query = json.loads(row(key + '-query', ['$VIVE_ROOT/surface/vive', 'core-api',
                directory + '/provider.vive', '--core-query', 'compiled', '--lake', '$LAKE'])['stdout'])
            if baseline_query is None: baseline_query = query
            assert query == baseline_query  # Body policy is not a custody type.
            names = {p['name'] for p in query['procedures']}
            assert {'target_first', 'late_ack', 'recycle', 'on_pending', 'on_late', 'on_ready', 'on_retired'} <= names
            assert not {'fixture_ready', 'decode_ack', 'decode_target'} & names
            contract = record['contracts'][key]
            if module_source or public_source:
                assert contract['admission'] == record['module_profile']
                assert contract['cleanup'] == 'no synthesized trap, cancellation, wait or finalizer'
            if source is not None:
                if public_source:
                    def cli(action, *extra):
                        return ['$VIVE_ROOT/surface/vive', action, directory + '/candidate.vive', *extra,
                            '--core-library', directory + '/provider.vive', '--core-query', 'compiled', '--lake', '$LAKE']
                    checked = json.loads(row(key + '-surface-check', cli('check'))['stdout'])
                    assert checked == dict(status='checked', profile='scalar-0', functions=1,
                        core_admission='not-run', private_unit_profile=record['module_profile'])
                    for mode in (('structured', 'source', 'auto') if key == 'baseline' else ('structured',)):
                        context = json.loads(row(key + '-context-' + mode,
                            ['$VIVE_ROOT/.venv/bin/python', '$VIVE_ROOT/surface/tools/context.py',
                             directory + '/candidate.vive', '--entry', 'finish', '--format', mode,
                             '--core-library', directory + '/provider.vive', '--lake', '$LAKE'])['stdout'])
                        item = context.get('functions', context.get('operation_contracts'))['finish']
                        assert {k: v for k, v in item.items() if k not in ('body', 'declaration', 'locations')} == contract
                        assert context['boundaries']['core_admission'] == 'not-run'
                        if key == 'baseline': assert context == record['module_snapshot']['contexts'][mode]
                    assert row(key + '-surface-emit', cli('emit-core-unit', '--entry', 'finish',
                        '--output', directory + '/client.vive', '--map', directory + '/map.json'))['stdout'] == ''
                    if key == 'baseline':
                        assert json.loads(row('baseline-api', cli('api'))['stdout']) == record['module_snapshot']['api']
                else:
                    refusal = row(key + '-public-refusal', ['$VIVE_ROOT/surface/vive', 'check',
                        directory + '/candidate.vive', '--core-library', directory + '/provider.vive',
                        '--core-query', 'compiled', '--lake', '$LAKE'], 2)
                    assert json.loads(refusal['stderr']) == dict(status='rejected', diagnostic=dict(code='S_SYNTAX',
                        message='expected ), found (', line=2, column=27, source='candidate.vive'))
                source_contract(contract, query, record['source_maps'][key], source, public_source=public_source)
                contract = contract['roles']
            else:
                assert [f['name'] for f in contract] == [*corpus['expected']['entry'], *corpus['plan']['result_words']]
            assert next(f for f in contract if f['name'] == 'ack') == corpus['expected']['extra']
            for edge in ('entry', 'ok', 'err'):
                assert set(f['name'] for f in contract if f[edge]) == set(corpus['expected'][edge])
            for field in contract:
                assert field['anchor'] == ('slot' if field['name'] in ('both', 'notice', 'ack') else None)
                assert field['core_type'] == dict(slot='slice<word>', both='Read<Both>',
                    notice='Receipt<Target>', ack='Receipt<Ack>').get(field['name'], 'word')
        entry = directory + '/entry.vive'
        checked = row(key + '-check', ['$VIVE_ROOT/core/.lake/build/bin/vive', 'check', entry])
        count = 25 if key == 'hand-core' or record.get('direct_entry') else 26
        assert admitted(checked['stdout'], count=count)
        reference, native = expected_rows(base, variant)
        assert row(key + '-reference', ['$LEAN', '--run', directory + '/Trace.lean', entry])['stdout'] == reference
        export = row(key + '-export', ['$VIVE_ROOT/core/.lake/build/bin/nativeC', 'export', entry, 'probe', 'vive_finish_probe'])
        assert export['stdout'] == 'Generated C remains outside Git.' and export['stdout_bytes'] > 0
        for profile, flags in PROFILES.items():
            binary = directory + '/' + profile
            row(key + '-' + profile + '-build', ['clang-18', '-std=c11', *flags,
                '-I', '$VIVE_ROOT/core/runtime', '-I', directory,
                '$VIVE_ROOT/core/bench/resource/read-continuations/host.c', '-o', binary])
            result = row(key + '-' + profile + '-run', [binary])
            assert result['stdin'] == base['inputs'] and result['stdout'] == native
    assert set(record['contracts']) == (set() if compact_core else {v['id'] for v in corpus['receiver_variants']})
    if source is not None: assert set(record['source_maps']) == set(record['contracts'])
    assert set(receipts) == wanted and record['counts'] == dict(reference=320, native=960)
