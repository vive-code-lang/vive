"""Validate every selected lexical-plan command against frozen frame observations."""
import json
import re

from surface.tests.operations.retire.evidence import commands, passed
from .check import ROOT, HERE, PROFILES, ENVIRONMENT, expected_rows


def validate(record):
    assert record['status'] == 'passed' and record['working_changes'] == []
    assert re.fullmatch('[0-9a-f]{40}', record['source_revision'])
    assert record['source_revision'] == record['core_tools_built_from']
    assert record['route'] == 'internal explicit-input plan; not public Surface source'
    assert record['public_admission'] is False and record['physical_adapter'] is False
    corpus = json.loads((HERE / 'cases.json').read_text())
    base = json.loads((ROOT / 'docs/research/results/core-read-continuations-replayed.json').read_text())['runs'][0]
    assert record['variants'] == corpus['receiver_variants'] and record['limits'] == corpus['limits']
    assert record['environment'] == ENVIRONMENT
    receipts = commands(record, 'label'); wanted = set()

    def row(label, argv):
        wanted.add(label); value = receipts[label]; passed(value)
        assert value['argv'] == argv
        return value

    assert 'clang version 18' in row('clang-version', ['clang-18', '--version'])['stdout'].lower()
    baseline_query = None
    for variant in [dict(id='hand-core', handler_refuses=None), *corpus['receiver_variants']]:
        key = variant['id']; directory = '$RUNS/' + key
        if key != 'hand-core':
            query = json.loads(row(key + '-query', ['$VIVE_ROOT/surface/vive', 'core-api',
                directory + '/provider.vive', '--core-query', 'compiled', '--lake', '$LAKE'])['stdout'])
            if baseline_query is None: baseline_query = query
            assert query == baseline_query  # Body policy is not a custody type.
            names = {p['name'] for p in query['procedures']}
            assert {'target_first', 'late_ack', 'recycle', 'on_pending', 'on_late', 'on_ready', 'on_retired'} <= names
            assert not {'fixture_ready', 'decode_ack', 'decode_target'} & names
            contract = record['contracts'][key]
            assert [f['name'] for f in contract] == [*corpus['expected']['entry'], *corpus['plan']['result_words']]
            assert next(f for f in contract if f['name'] == 'ack') == corpus['expected']['extra']
            for edge in ('entry', 'ok', 'err'):
                assert [f['name'] for f in contract if f[edge]] == corpus['expected'][edge]
            for field in contract:
                assert field['anchor'] == ('slot' if field['name'] in ('both', 'notice', 'ack') else None)
                assert field['core_type'] == dict(slot='slice<word>', both='Read<Both>',
                    notice='Receipt<Target>', ack='Receipt<Ack>').get(field['name'], 'word')
        entry = directory + '/entry.vive'
        checked = row(key + '-check', ['$VIVE_ROOT/core/.lake/build/bin/vive', 'check', entry])
        assert checked['stdout'].strip() == ('checked 25 typed procedures' if key == 'hand-core' else 'checked 26 typed procedures')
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
    assert set(record['contracts']) == {v['id'] for v in corpus['receiver_variants']}
    assert set(receipts) == wanted and record['counts'] == dict(reference=320, native=960)
