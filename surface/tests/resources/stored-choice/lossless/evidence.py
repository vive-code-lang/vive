"""Lossless archive of native receipts; observations come from actual stdout."""
from copy import deepcopy
import json
from pathlib import Path
import re

from .check import decode

HERE = Path(__file__).resolve().parent
SCOPE = ('Actual finite direct-ABI native observations with the manual Core control. '
         'Scripted Reference execution and cleanup syntax remain pending. Physical '
         'close succeeds before injected consuming refusal; no native-fault or '
         'failed-OS-close retry guarantee, timing or efficiency result.')


def archive(report):
    data = deepcopy(report)
    data['format'] = 'lossless-native-receipt-views-v1'
    data['frozen_corpus_limits'] = data.pop('limits')
    data['limits'] = SCOPE
    receipts = {c['label']: c for c in data['commands']}
    for row in data['runs']:
        label = row['strategy'] + '-' + row['mode'] + '-run'
        assert row.pop('observations') == [decode(line) for line in receipts[label]['stdout'].splitlines()]
        row['receipt'] = label
    return data


def validate(data):
    corpus = json.loads((HERE / 'cases.json').read_text())
    assert data['format'] == 'lossless-native-receipt-views-v1'
    assert data['status'] == 'passed' and data['working_changes'] == []
    assert data['source_revision'] == data['core_tools_built_from']
    assert re.fullmatch('[0-9a-f]{40}', data['source_revision'])
    assert data['limits'] == SCOPE and data['frozen_corpus_limits'] == corpus['limits']
    assert data['native_execution'] and not data['reference_execution'] and not data['new_syntax_admission']
    assert data['cases'] == len(corpus['cases']) == 31 and data['native_observations'] == 279
    assert data['ordinary_errors_observed'] and data['zero_error_distinguished'] and data['traps_unpublished']
    receipts = {c['label']: c for c in data['commands']}
    assert len(receipts) == len(data['commands']) == 28
    assert all(c['exit_code'] == 0 and not c['stderr'] and c.get('outcome') != 'timeout' for c in receipts.values())
    assert receipts['surface-check']['argv'][:2] == ['$VIVE_ROOT/surface/vive', 'check']
    variants = {'original': 0, 'second-value-256': 1, 'second-refuses': 2}
    inputs = ''.join(' '.join(map(str, c['input'] + [variants[c.get('provider_variant', 'original')]])) + '\n'
                     for c in corpus['cases'])
    expected = [c['expected'] for c in corpus['cases']]
    seen = set()
    for row in data['runs']:
        strategy, mode = row['strategy'], row['mode']
        assert strategy in ('inline', 'shared', 'core') and mode in ('O0', 'O2', 'sanitized')
        assert (strategy, mode) not in seen
        seen.add((strategy, mode))
        label = strategy + '-' + mode
        assert row['receipt'] == label + '-run'
        receipt = receipts[row['receipt']]
        assert receipt['stdin'] == inputs
        observed = [decode(line) for line in receipt['stdout'].splitlines()]
        assert observed == expected
        build = receipts[label + '-build']['argv']
        assert receipt['argv'] == [build[-1]] and build[0] == 'clang-18'
        if mode == 'sanitized':
            assert '-fsanitize=address,undefined' in build and '-fno-sanitize-recover=all' in build
        exported = receipts[strategy + '-export']
        assert exported['stdout_bytes'] > 0
        assert exported['argv'][-4:] == ['--trust-foreign-module',
            '$VIVE_ROOT/core/bench/resource/escaping-choice/handles.vive',
            '--trust-foreign-module', '$VIVE_ROOT/surface/tests/resources/stored-choice/lossless/provider.vive']
        if strategy != 'core':
            emit = receipts[strategy + '-emit']['argv']
            assert emit[:2] == ['$VIVE_ROOT/surface/vive', 'emit-core-export'] and '--map' in emit
            assert emit[emit.index('--calls') + 1] == strategy
    assert len(seen) == 9
