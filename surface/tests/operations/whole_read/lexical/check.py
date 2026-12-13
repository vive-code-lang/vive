#!/usr/bin/env python3
"""Replay the typed read client and provider edits against frozen Core and native histories."""
import argparse
import json
import os
from pathlib import Path
import shlex
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
sys.path.insert(0, str(ROOT))

from surface.tests.operations.whole_read.lexical.source.edits import check as edits
from surface.tests.operations.whole_read.lexical.source.edits.check import CORE, PEER, replace_once

# Names and flags used by the archived receipts.
PROFILES = {'clang_O0': ['-O0'], 'clang_O2': ['-O2'],
    'sanitized': ['-O1', '-g', '-fsanitize=address,undefined', '-fno-sanitize-recover=all']}
ENVIRONMENT = {'ASAN_OPTIONS': 'detect_leaks=1', 'UBSAN_OPTIONS': 'halt_on_error=1'}


def expected_rows(base, variant):
    """Transform only the separately frozen refusal/policy observations."""
    reference = [line.split('\t') for line in base['reference'].splitlines()]
    native = [line.split() for line in base['native'].splitlines()]
    differences = 0
    for ref, nat in zip(reference, native, strict=True):
        if ref[3] == '1': continue
        handler = ref[4].split()[0]
        if handler == variant.get('handler_refuses'):
            ref[5:7] = ['false', '']
            nat[:5] = ['0', '29', '29', '29', '29']
            differences += 1
        elif variant['id'] == 'mislabel-retirement' and handler == 'on_retired':
            words = ref[6].split(); words[0] = '2'; ref[6] = ' '.join(words)
            nat[1] = '2'; differences += 1
        elif variant['id'] == 'write-before-target-validation' and handler == 'on_pending':
            assert ',99)' in ref[4]
            ref[4] = ref[4].replace(',99)', ',0)')
            words = ref[6].split(); words[1] = '0'; ref[6] = ' '.join(words)
            nat[2] = nat[7] = '0'; differences += 1
    assert differences > 0 if variant['id'] not in ('baseline', 'hand-core') else differences == 0
    return '\n'.join('\t'.join(row) for row in reference) + '\n', '\n'.join(' '.join(row) for row in native) + '\n'


corpus = json.loads((HERE / 'cases.json').read_text())
changes = json.loads((HERE / 'source/edits/cases.json').read_text())
receivers = {row['id']: row for row in corpus['receiver_variants']}
repairs = {
    'reorder-stale': ('on_ready(..)', 'on_ready(slot, data, next, kind, payload, identity, receipt)'),
    'rename-repaired': ('on_ready(..)', 'on_ready(.., generation: identity)'),
    'ambient-input': ('notice: ack)', 'notice: ack, context: data)'),
    'swap-source-outputs': ('on_ready(..)', 'on_ready(.., payload: identity, identity: payload)'),
    'retained-handled': ('invoke on_late(..)?', 'if try invoke on_late(..) return\n      invoke on_retired(..)?'),
}


def prepare(out, key='baseline'):
    provider = edits.provider_source(key)
    if handler := receivers.get(key, {}).get('handler_refuses'):
        discard = ''.join('  drop ' + n + '\n' for n in corpus['plan']['result_words'])
        provider = edits.edit_procedure(provider, handler,
            lambda body: replace_once(body, '  return ok', discard + '  return err'))
    (out / 'provider.vive').write_text(provider)
    client = (HERE / ('direct/finish.vive' if key == 'hand-core' else 'finish.vive.in')).read_text()
    if key in repairs:
        client = replace_once(client, *repairs[key])
    # The public probe and its private client share a file. Both clients supply zero.
    probe = (PEER / 'entry.vive.in').read_text()
    probe = probe[probe.index('pub proc probe'):]
    probe = replace_once(probe, '  set word 0\n  call finish_read slot both target ack word',
                         '  call finish_read slot both target ack')
    path = out / 'entry.vive'
    path.write_text(client + '\n' + probe)
    return path


def run(argv, stdin=None):
    return subprocess.run(argv, input=stdin, cwd=ROOT, check=True, text=True,
                          stdout=subprocess.PIPE, env={**os.environ, **ENVIRONMENT}).stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifacts', type=Path, required=True)
    parser.add_argument('--lake', default='lake')
    args = parser.parse_args()
    root = args.artifacts.resolve()
    root.mkdir(parents=True)
    baseline = json.loads((ROOT / changes['baseline']).read_text())['runs'][0]
    lean = [args.lake, '-d', CORE, 'env', 'lean', '--run']
    cc = [os.environ.get('CC', 'cc'), '-std=c11', *shlex.split(os.environ.get('CFLAGS', '-O2'))]
    cases = ['hand-core', *receivers, *(c['id'] for c in changes['cases']
                                       if 'refusal' not in c and c['id'] not in receivers)]
    for key in cases:
        out = root / key
        out.mkdir()
        entry = prepare(out, key)
        if key == 'baseline':
            custody = run([*lean, PEER / 'Custody.lean', entry])
            (out / 'custody.txt').write_text(custody)
        if key in receivers:
            reference, native = expected_rows(baseline, receivers[key])
        else:
            reference, native = edits.expected_rows(baseline, key)
        observed = run([*lean, PEER / 'Trace.lean', entry])
        (out / 'reference.tsv').write_text(observed)
        assert observed == reference, (key, 'reference')
        code = run([CORE / '.lake/build/bin/nativeC', 'export', entry, 'probe', 'vive_finish_probe'])
        (out / 'generated.c').write_text(code)
        run([*cc, '-I', CORE / 'runtime', '-I', out, PEER / 'host.c', '-o', out / 'host'])
        observed = run([out / 'host'], baseline['inputs'])
        (out / 'native.tsv').write_text(observed)
        assert observed == native, (key, 'native')
    print(f"{len(cases)} clients, {len(baseline['inputs'].splitlines())} histories each, Reference and {cc}")


if __name__ == '__main__':
    main()
