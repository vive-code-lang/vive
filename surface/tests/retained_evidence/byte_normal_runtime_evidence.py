"""Validate normal Source/native receipts against frozen values and AV1 tape."""
from importlib import import_module
import json
from pathlib import Path
import re

from .byte_normal_evidence import api_identity, base, native_reply
from .byte_normal_tools_evidence import literal_body
from surface.tests.retained_evidence.core_source import admitted

ROOT = Path(__file__).resolve().parents[3]
FAMILY = ROOT / 'surface/tests/libraries/borrowed-bytes'
HERE = FAMILY / 'admission'
CORE = '$VIVE_ROOT/core/.lake/build/bin/'
MODES = {'O0': ['-O0'], 'O2': ['-O2'], 'sanitized': [
    '-O1', '-g', '-fsanitize=address,undefined', '-fno-sanitize-recover=all', '-fno-omit-frame-pointer']}
tape = import_module('surface.tests.libraries.borrowed-bytes.av1.tape')


def source_header(row, entry):
    if entry == 'window':return row
    words = ([0, row['words'][0]] if row['ok'] else [1, 0]) if entry == 'ignore' else (
        [1, *row['words']] if row['ok'] else [0, 0, 0, 0])
    return dict(bytes=row['bytes'], inputs=[], ok=True, words=words)


def validate(data):
    base(data, 'normal-source-byte-runtime-v1')
    plan = json.loads((HERE / 'normal-runtime.json').read_text())
    corpus = json.loads((HERE / 'candidate.json').read_text())
    correction = json.loads((HERE / 'candidate-corrections.json').read_text())
    tools = json.loads((HERE / 'normal-tools.json').read_text())
    expected = json.loads((HERE / 'candidate-runtime.json').read_text())
    windows = json.loads((FAMILY / 'window-outcomes/cases.json').read_text())
    guards = json.loads((FAMILY / 'window-outcomes/guards.json').read_text())
    prefix = 'surface/tests/libraries/borrowed-bytes/'
    assert data['extra_freezes'] == {prefix + 'admission/normal-runtime.json': '53577b4ad4273b3358bfde80290db9bbd40ed17a',
        **{prefix + 'window-outcomes/' + p: '58f089758b222654cbc08ef5281e9b7cecaa7607' for p in ('source.vive', 'provider.vive', 'cases.json')},
        **{prefix + 'window-outcomes/' + p: 'f6b485bd23c8648700bfa91f7557acb8947aac41' for p in ('guards.json', 'invalid-payload.vive')},
        **{prefix + 'av1/' + p: '6525548284e74d50c94cb022e4916998243f02a0' for p in ('header-cases.json', 'headers.bin')}}
    commands = {c['label']: c for c in data['commands']}
    artifacts = {a['subject']: a for a in data['artifacts']}
    assert len(commands) == len(data['commands']) == 2308
    assert len(artifacts) == len(data['artifacts']) == 46
    used, observations, subjects = set(), [], []

    def command(label, *, code=0):
        row = commands[label]
        used.add(label)
        assert row['exit_code'] == code and not row['stderr'] and 'outcome' not in row
        return row['stdout']

    command('clang-version')
    command('lean-version')
    for row in corpus['accepted']:
        if not row['runtime']:continue
        source = (correction['files'] if row['id'] == correction['case'] else row['files'])['source.vive']
        body = literal_body(source, row['entry'])
        replacement = next(r['body'] for r in tools['replacements'] if r['id'] == row['id'])
        rows = corpus['unused_root_cases'] if row['runtime'] == 'unused-root' else expected['cases'][row['runtime']]
        for calls in ('inline', 'shared'):
            for state in ('original', 'edited'):
                label = row['id'] + '-' + calls + '-' + state
                subjects.append((label, row['entry'], calls, source if state == 'original' else source.replace(body, replacement, 1),
                    rows, 1 if row['runtime'] == 'unused-root' else 2, 'guarded'))
    source = (HERE / plan['window_source']).read_text()
    for provider in plan['window_providers']:
        for entry in ('run', 'ignore'):
            body = literal_body(source, entry)
            rows = []
            for row in windows['cases']:
                outcome = next(r for r in guards['cases'] if r['id'] == row['id']) if 'invalid' in provider else row
                rows.append({**row, 'ok': outcome['ok'], 'words': outcome['words'] if entry == 'run' or not outcome['ok'] else [1]})
            for calls in ('inline', 'shared'):
                for state in ('original', 'edited'):
                    label = Path(provider).stem + '-' + entry + '-' + calls + '-' + state
                    subjects.append((label, entry, calls, source if state == 'original' else source.replace(body, plan['window_bodies'][entry], 1),
                        rows, 4 if entry == 'run' else 1, 'guarded'))
    frozen = json.loads((FAMILY / 'av1/header-cases.json').read_text())
    original = tape.decode((FAMILY / 'av1/headers.bin').read_bytes())
    literals = [dict(bytes=list(bytes.fromhex(r['hex'])), ok=r['ok'], words=r.get('words', [])) for r in frozen['headers']]
    ranges = [dict(bytes=list(bytes.fromhex(r['hex'])), inputs=[r['first'], r['end']],
        ok=not r.get('trap', False), words=r.get('words', [])) for r in frozen['windows']]
    for calls in ('inline', 'shared'):
        for entry, outputs in plan['av1_entries'].items():
            rows = original + literals if entry == 'header' else ranges if entry == 'window' else literals
            subjects.append(('av1-' + calls + '-' + entry, entry, calls, (HERE / plan['av1_source']).read_text(),
                             rows, outputs, 'av1'))
    assert {s[0] for s in subjects} == set(artifacts)
    for label, entry, calls, source, rows, outputs, kind in subjects:
        artifact = artifacts[label]
        assert artifact['source'] == source
        api = json.loads(command(label + '-api'))
        assert api == artifact['api'] and api['profile'] == 'scalar-0-readonly-bytes'
        assert api['functions'][entry]['access'] == {'input': 'view'}
        api_identity(api)
        emitted = commands[label + '-emit']
        assert emitted['argv'][0:2] == ['$VIVE_ROOT/surface/vive', 'emit-core-export']
        assert emitted['argv'][emitted['argv'].index('--calls') + 1] == calls
        assert command(label + '-emit') == ''
        assert admitted( command(label + '-check'))
        assert ':bytes' in artifact['core'] and ':mutbytes' not in artifact['core']
        assert artifact['map']['mappings'] and all(1 <= m['core_line'] <= len(artifact['core'].splitlines()) for m in artifact['map']['mappings'])
        if label.endswith('-edited'):
            inspected = json.loads(command(label + '-inspect'))
            applied = json.loads(command(label + '-apply'))
            argv = commands[label + '-apply']['argv']
            assert argv[argv.index('--expect') + 1] == inspected['revision']
            assert inspected['validation'] == applied['validation'] == 'surface-check-passed'
            assert applied['core_admission'] == 'not-run' and inspected['revision'] != applied['revision']
        selected = ([dict(bytes=list(bytes.fromhex(r['hex'])), inputs=r['inputs'], ok=r['ok'], words=r['words']) for r in rows]
                    if kind == 'guarded' else [source_header(r, entry) for r in rows])
        actual = json.loads(command(label + '-reference'))
        assert actual == dict(cases=len(rows), accepted=sum(r['ok'] for r in selected),
            refused=sum(not r['ok'] for r in selected), unchanged_memory=len(rows), allocations=0)
        observations.append(dict(subject=label, receiver='reference', observed=actual))
        assert ('vive_window(' if kind == 'guarded' or entry == 'window' else 'vive_source(') in command(label + '-export')
        for mode, flags in MODES.items():
            argv = commands[label + '-' + mode + '-build']['argv']
            assert argv[:2] == ['clang-18', '-std=c11'] and argv[2:2 + len(flags)] == flags
            assert ('-DOUTPUT_WORDS=' if kind == 'guarded' else '-DOUTPUTS=') + str(outputs) in argv
            command(label + '-' + mode + '-build')
            if kind == 'guarded' or entry == 'window':
                native_rows = rows if kind == 'guarded' else frozen['windows']
                for placement in ('left', 'right'):
                    for row, expected_row in zip(native_rows, selected):
                        actual = json.loads(command(label + '-' + mode + '-' + placement + '-' + row['id']))
                        native_reply(actual, dict(ok=expected_row['ok'], words=expected_row['words']))
                        observations.append(dict(subject=label, receiver='native', mode=mode, placement=placement,
                                                 case=row['id'], observed=actual))
            else:
                suites = ([('original', original)] if entry == 'header' else []) + [('literals', literals)]
                for suite, tape_rows in suites:
                    actual = list(map(int, command(label + '-' + mode + '-' + suite).split()))
                    assert actual == [len(tape_rows), sum(r['ok'] for r in tape_rows), sum(not r['ok'] for r in tape_rows)]
                    observations.append(dict(subject=label, receiver='native', mode=mode, suite=suite, observed=actual))
    assert used == set(commands) and observations == data['observations']
    assert data['core_admissions'] == 46 and data['reference_observations'] == 9266 and data['native_observations'] == 28734
