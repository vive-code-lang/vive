#!/usr/bin/env python3
"""Replay original and edited normal byte Source against independent old oracles."""
from importlib import import_module
import json
from pathlib import Path
import struct
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT))
from surface.tests.retained_evidence.core_source import matches_fixture
from surface.tests.cross_layer.byte_normal_support import CORE, FAMILY, HERE, MODES, NormalByteRun

av1 = import_module('surface.tests.libraries.borrowed-bytes.av1.check')
tape = import_module('surface.tests.libraries.borrowed-bytes.av1.tape')


def main():
    with NormalByteRun('normal-source-byte-runtime-v1') as run:
        data = run.data
        plan = json.loads((HERE / 'normal-runtime.json').read_text())
        data.update(extra_freezes={}, artifacts=[], observations=[], core_admissions=0,
                    reference_observations=0, native_observations=0)
        for revision, paths in [('53577b4a', ['admission/normal-runtime.json']),
                ('58f08975', ['window-outcomes/source.vive', 'window-outcomes/provider.vive', 'window-outcomes/cases.json']),
                ('f6b485bd', ['window-outcomes/guards.json', 'window-outcomes/invalid-payload.vive']),
                (plan['av1_oracle_freeze'], ['av1/header-cases.json', 'av1/headers.bin'])]:
            revision = run.git('rev-parse', revision)
            for relative in paths:
                path = FAMILY / relative
                captured = subprocess.check_output(
                    ['git', 'show', revision + ':' + str(path.relative_to(ROOT))], cwd=ROOT)
                assert matches_fixture(path, captured)
                data['extra_freezes'][str(path.relative_to(ROOT))] = revision
        run.run('clang-version', ['clang-18', '--version'])
        run.run('lean-version', [run.lake, 'env', 'lean', '--version'], cwd=ROOT / 'core')

        def product(label, place, source, provider, entry, calls):
            place.mkdir()
            program, mapping = place / 'program.vive', place / 'program.map.json'
            api = run.cli(label + '-api', ['api'], source, provider, ['--entry', entry])
            assert api['profile'] == 'scalar-0-readonly-bytes'
            assert run.cli(label + '-emit', ['emit-core-export'], source, provider,
                ['--entry', entry, '--calls', calls, '--output', program, '--map', mapping], json_reply=False) == ''
            run.run(label + '-check', [CORE / 'vive', 'check', program])
            data['core_admissions'] += 1
            data['artifacts'].append(dict(subject=label, source=source.read_text(),
                provider=provider.read_text() if provider else None, api=api,
                core=run.norm(program.read_text()), map=json.loads(mapping.read_text())))
            return program, api

        def reference(label, program, rows):
            cases = program.parent / 'cases.json'
            cases.write_text(json.dumps(rows) + '\n')
            actual = json.loads(run.run(label + '-reference', [run.lake, 'env', 'lean', '--run',
                FAMILY / 'av1/Reference.lean', program, 'surface_export', cases], cwd=ROOT / 'core'))
            assert actual == dict(cases=len(rows), accepted=sum(r['ok'] for r in rows),
                refused=sum(not r['ok'] for r in rows), unchanged_memory=len(rows), allocations=0)
            data['observations'].append(dict(subject=label, receiver='reference', observed=actual))
            data['reference_observations'] += len(rows)

        def guarded(label, program, rows, outputs):
            selected = [dict(bytes=list(bytes.fromhex(r['hex'])), inputs=r['inputs'],
                             ok=r['ok'], words=r['words']) for r in rows]
            reference(label, program, selected)
            c = program.parent / 'generated.c'
            c.write_text(run.run(label + '-export', [CORE / 'nativeC', 'export', program, 'surface_export', 'vive_window']))
            for mode, flags in MODES.items():
                binary = program.parent / mode
                run.run(label + '-' + mode + '-build', ['clang-18', '-std=c11', *flags,
                    '-DOUTPUT_WORDS=' + str(outputs), '-I', ROOT / 'core/runtime', c,
                    FAMILY / 'window-outcomes/observer.c', '-o', binary])
                for placement in ('left', 'right'):
                    for row in rows:
                        actual = json.loads(run.run(label + '-' + mode + '-' + placement + '-' + row['id'],
                            [binary, row['hex'], *map(str, row['inputs']), placement]))
                        assert actual == dict(ok=row['ok'], words=row['words'])
                        data['observations'].append(dict(subject=label, receiver='native', mode=mode,
                            placement=placement, case=row['id'], observed=actual))
                        data['native_observations'] += 1
            run.save()

        for row in run.corpus['accepted']:
            if not row['runtime']:
                continue
            for calls in ('inline', 'shared'):
                directory, source, provider = run.fixture(row, row['id'] + '-' + calls)
                original_api = None
                for state in ('original', 'edited'):
                    run.unchanged()
                    label = row['id'] + '-' + calls + '-' + state
                    if state == 'edited':
                        inspected = run.cli(label + '-inspect', ['edit', 'inspect'], source, provider, ['--entry', row['entry']])
                        body = directory / 'body.txt'
                        body.write_text(next(r['body'] for r in run.contract['replacements'] if r['id'] == row['id']))
                        applied = run.cli(label + '-apply', ['edit', 'apply'], source, provider,
                            ['--entry', row['entry'], '--expect', inspected['revision'], '--body-file', body])
                        assert applied['validation'] == 'surface-check-passed'
                    program, api = product(label, directory / state, source, provider, row['entry'], calls)
                    if original_api is None:
                        original_api = api
                    assert api == original_api
                    rows = run.corpus['unused_root_cases'] if row['runtime'] == 'unused-root' else run.runtime['cases'][row['runtime']]
                    guarded(label, program, rows, 1 if row['runtime'] == 'unused-root' else 2)

        corpus = json.loads((FAMILY / 'window-outcomes/cases.json').read_text())
        guards = json.loads((FAMILY / 'window-outcomes/guards.json').read_text())
        for provider_relative in plan['window_providers']:
            for entry in ('run', 'ignore'):
                for calls in ('inline', 'shared'):
                    stem = Path(provider_relative).stem + '-' + entry + '-' + calls
                    directory = run.out / stem
                    directory.mkdir()
                    source, provider = directory / 'source.vive', directory / 'provider.vive'
                    source.write_bytes((HERE / plan['window_source']).read_bytes())
                    provider.write_bytes((HERE / provider_relative).read_bytes())
                    original_api = None
                    for state in ('original', 'edited'):
                        label = stem + '-' + state
                        if state == 'edited':
                            inspected = run.cli(label + '-inspect', ['edit', 'inspect'], source, provider, ['--entry', entry])
                            body = directory / 'body.txt'
                            body.write_text(plan['window_bodies'][entry])
                            applied = run.cli(label + '-apply', ['edit', 'apply'], source, provider,
                                ['--entry', entry, '--expect', inspected['revision'], '--body-file', body])
                            assert applied['validation'] == 'surface-check-passed'
                        program, api = product(label, directory / state, source, provider, entry, calls)
                        if original_api is None:
                            original_api = api
                        assert api == original_api
                        rows = []
                        for row in corpus['cases']:
                            outcome = next(c for c in guards['cases'] if c['id'] == row['id']) if 'invalid' in provider_relative else row
                            words = outcome['words'] if entry == 'run' or not outcome['ok'] else [1]
                            rows.append({**row, 'ok': outcome['ok'], 'words': words})
                        guarded(label, program, rows, 4 if entry == 'run' else 1)

        av1dir = FAMILY / 'av1'
        frozen = json.loads((av1dir / 'header-cases.json').read_text())
        original = tape.decode((av1dir / 'headers.bin').read_bytes())
        literals = [dict(bytes=list(bytes.fromhex(c['hex'])), ok=c['ok'], words=c.get('words', [])) for c in frozen['headers']]
        windows = [dict(bytes=list(bytes.fromhex(c['hex'])), inputs=[c['first'], c['end']],
            ok=not c.get('trap', False), words=c.get('words', [])) for c in frozen['windows']]
        literal_tape = bytearray(struct.pack('<I', len(literals)))
        for row in literals:
            literal_tape += struct.pack('<5I', len(row['bytes']), int(row['ok']),
                *(row['words'] if row['ok'] else [0, 0, 0])) + bytes(row['bytes'])
        literal_file = run.out / 'header-literals.bin'
        literal_file.write_bytes(literal_tape)
        for calls in ('inline', 'shared'):
            directory = run.out / ('av1-' + calls)
            directory.mkdir()
            source = directory / 'source.vive'
            source.write_bytes((HERE / plan['av1_source']).read_bytes())
            provider = ROOT / 'ports/ffmpeg/av1_obu/header.vive'
            for entry, outputs in plan['av1_entries'].items():
                label = 'av1-' + calls + '-' + entry
                program, api = product(label, directory / entry, source, provider, entry, calls)
                rows = original + literals if entry == 'header' else windows if entry == 'window' else literals
                selected = [av1.source_case(row, entry) for row in rows]
                reference(label, program, selected)
                c = program.parent / 'generated.c'
                symbol = 'vive_window' if entry == 'window' else 'vive_source'
                c.write_text(run.run(label + '-export', [CORE / 'nativeC', 'export', program, 'surface_export', symbol]))
                for mode, flags in MODES.items():
                    binary = program.parent / mode
                    observer = av1dir / ('windows.c' if entry == 'window' else 'source-headers.c')
                    run.run(label + '-' + mode + '-build', ['clang-18', '-std=c11', *flags,
                        '-DOUTPUTS=' + str(outputs), '-I', ROOT / 'core/runtime', c, observer, '-o', binary])
                    if entry == 'window':
                        for placement in ('left', 'right'):
                            for case, row in zip(frozen['windows'], selected):
                                actual = json.loads(run.run(label + '-' + mode + '-' + placement + '-' + case['id'],
                                    [binary, case['hex'], str(case['first']), str(case['end']), placement]))
                                assert actual == dict(ok=row['ok'], words=row['words'])
                                data['observations'].append(dict(subject=label, receiver='native', mode=mode,
                                    placement=placement, case=case['id'], observed=actual))
                                data['native_observations'] += 1
                    else:
                        suites = ([('original', av1dir / 'headers.bin', original)] if entry == 'header' else []) + [
                            ('literals', literal_file, literals)]
                        for suite, path, taped in suites:
                            actual = list(map(int, run.run(label + '-' + mode + '-' + suite, [binary, path]).split()))
                            assert actual == [len(taped), sum(r['ok'] for r in taped), sum(not r['ok'] for r in taped)]
                            data['observations'].append(dict(subject=label, receiver='native', mode=mode,
                                suite=suite, observed=actual))
                            data['native_observations'] += len(taped)
                    run.save()
        assert len(data['artifacts']) == data['core_admissions'] == 46
        assert data['reference_observations'] == plan['expected_reference_observations'] == 9266
        assert data['native_observations'] == plan['expected_native_observations'] == 28734
        run.save()
    print('PASS:46 actual normal original/edited artifacts;9266 Reference/28734 native observations;old AV1 tape retained')


if __name__ == '__main__':
    main()
