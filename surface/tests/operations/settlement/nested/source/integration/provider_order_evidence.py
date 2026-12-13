"""Validate actual query, admission and independent provider-order observations."""
import json
import re
from pathlib import Path

from surface.tests.operations.retire.evidence import commands, passed
from surface.tests.operations.settlement.nested.source.ordering.check import PROFILES, ENVIRONMENT

HERE = Path(__file__).resolve().parent


def validate(record):
    assert record['status'] == 'passed' and not record['working_changes']
    assert re.fullmatch('[0-9a-f]{40}', record['source_revision'])
    assert record['source_revision'] == record['core_tools_built_from']
    assert record['entry_route'] == 'modules.load(experimental_nested=True)'
    assert record['public_admission'] is False and record['environment'] == ENVIRONMENT
    corpus = json.loads((HERE / 'provider-order.json').read_text())
    assert record['limits'] == corpus['limits']
    receipts = commands(record, 'label'); wanted = set(); observed = set()

    def row(label, argv):
        wanted.add(label); value = receipts[label]; passed(value)
        assert value['argv'] == argv
        return value

    cc = receipts['clang-version']['argv'][0]
    assert 'clang version' in row('clang-version', [cc, '--version'])['stdout'].lower()
    directory = '$RUNS/same-path'; path = directory + '/protocol.vive'
    assert len(record['variants']) == len(corpus['variants']) == 5
    for case, variant in zip(corpus['variants'], record['variants']):
        name = case['id']; assert variant['id'] == name
        assert variant['emission_origin'] == ('before' if name == 'stale-unit' else name)
        order = ['slot', 'right', 'left'] if case['reordered'] else ['slot', 'left', 'right']
        assert variant['provider_formals'] == order
        query = row(name + '-query', ['$VIVE_ROOT/surface/vive', 'core-api', path,
                                      '--core-query', 'compiled', '--lake', '$LAKE'])
        procs = json.loads(query['stdout'])['procedures']
        assert not set(corpus['private_callees']) & {p['name'] for p in procs}
        pair = next(p for p in procs if p['name'] == 'fixture_pair')
        assert pair == dict(name='fixture_pair', params=[], keyParams=[], orderParams=[], formals=[
            dict(name=f, ty={'kind': 'slice', 'element': {'kind': 'word'}} if f == 'slot' else {'kind': 'word'},
                 entry=f == 'slot', ok=True, err=True, loanFrom=None) for f in order])
        contract = variant['contract']
        assert contract['experimental'] is True and contract['public'] is False
        assert contract['admission'] == 'experimental-private-nested-continuation'
        assert contract['result_fields'] == corpus['result_fields']
        assert contract['identity_forwarded_exits'] == ['err'] and contract['bound_literals'] == {}
        assert {edge: [f['name'] for f in contract['roles'] if f[edge]]
                for edge in ('entry', 'ok', 'err')} == corpus['contract']
        row(name + '-check', ['$VIVE_ROOT/core/.lake/build/bin/vive', 'check', path])
        label = name + '-reference'; observed.add(label)
        reference = row(label, ['$LAKE', 'env', 'lean', '--run',
            '$VIVE_ROOT/surface/tests/results/Reference.lean', path, 'fixture_observe', '-'])
        success = case['initial_exit'] == 'ok'
        expected = dict(inputs=[], fault=None, ok=success,
                        words=case['words'] if success else corpus['reference_refusal_words'])
        assert json.loads(reference['stdout']) == record['observations'][label] == expected
        export = row(name + '-export', ['$VIVE_ROOT/core/.lake/build/bin/nativeC',
                                        'export', path, 'fixture_observe', 'vive_order_observe'])
        assert export['stdout'] == 'Generated C remains outside Git.' and export['stdout_bytes'] > 0
        for profile, flags in PROFILES.items():
            binary = directory + '/' + name + '-' + profile + '.bin'
            row(name + '-' + profile + '-cc', [cc, '-std=c11', *flags, '-I', '$VIVE_ROOT/core/runtime',
                '-I', directory, '$VIVE_ROOT/surface/tests/operations/settlement/nested/source/ordering/observer.c', '-o', binary])
            label = name + '-' + profile; observed.add(label)
            native = row(label, [binary])
            assert json.loads(native['stdout']) == record['observations'][label] == dict(ok=success, words=case['words'])
    assert [r['callee'] for r in record['private_refusals']] == corpus['private_callees']
    for refusal in record['private_refusals']:
        assert refusal['diagnostic'] == dict(code=corpus['private_diagnostic'],
            message='operation must have exactly one public declaration', line=1, column=50, source='candidate.vive')
    assert set(receipts) == wanted and set(record['observations']) == observed
    assert [record[k] for k in ('normal_reference', 'normal_native', 'stale_reference', 'stale_native')] == [4, 12, 1, 3]
