#!/usr/bin/env python3
"""Replay frozen window/refusal literals through internal Source and real Core tools."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT))
from surface.compiler.core_calls import CoreLibrary
from surface.compiler.frontend import Checked, Emitter
from surface.compiler.shared import emit_shared
from surface.tests.cross_layer.processes import run_process

FAMILY = ROOT / 'surface/tests/libraries/borrowed-bytes/window-outcomes'
REFERENCE = ROOT / 'surface/tests/libraries/borrowed-bytes/av1/Reference.lean'
MODES = {'O0': ['-O0'], 'O2': ['-O2'], 'sanitized': [
    '-O1', '-g', '-fsanitize=address,undefined', '-fno-sanitize-recover=all', '-fno-omit-frame-pointer']}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lake', type=Path, required=True)
    parser.add_argument('--core-tools-built-from', required=True)
    parser.add_argument('--contract-freeze', required=True)
    parser.add_argument('--guard-freeze', required=True)
    parser.add_argument('--artifacts', type=Path, required=True)
    args = parser.parse_args()
    lake, out = args.lake.absolute(), args.artifacts.resolve()
    out.mkdir(parents=True, exist_ok=False)
    core = ROOT / 'core/.lake/build/bin'
    paths = ['core', 'surface/compiler', 'surface/tests/cross_layer', str(FAMILY.relative_to(ROOT)),
             str(REFERENCE.relative_to(ROOT))]

    def git(*options):
        return subprocess.check_output(['git', *options], cwd=ROOT, text=True).strip()

    pin, built = git('rev-parse', 'HEAD'), git('rev-parse', args.core_tools_built_from)

    def unchanged():
        assert git('rev-parse', 'HEAD') == pin, 'HEAD changed during qualification'
        assert not git('status', '--porcelain', '--', *paths), 'guarded source changed'

    unchanged()
    assert not git('diff', built, pin, '--', 'core'), 'Core differs from actual tool build pin'
    freezes = {}
    for revision, files in ((args.contract_freeze, ['source.vive', 'provider.vive', 'control.vive', 'cases.json']),
                            (args.guard_freeze, ['guards.json', 'invalid-payload.vive'])):
        frozen = git('rev-parse', revision)
        for name in files:
            path = FAMILY / name
            expected = subprocess.check_output(['git', 'show', frozen + ':' + str(path.relative_to(ROOT))], cwd=ROOT)
            assert path.read_bytes() == expected, f'{name} changed after its freeze'
            freezes[name] = frozen
    corpus = json.loads((FAMILY / 'cases.json').read_text())
    guards = json.loads((FAMILY / 'guards.json').read_text())
    source = (FAMILY / 'source.vive').read_text()
    data = dict(status='running', route='internal-byte-window-outcomes-v1', source_revision=pin,
                core_tools_built_from=built, source_dirty=False, freezes=freezes,
                normal_byte_admission=False, core_implementation_changes=False,
                source=source, cases=corpus, guards=guards, commands=[], providers=[], artifacts=[],
                observations=[], reference_observations=0, native_observations=0,
                wrong_reference_observations=0, wrong_native_observations=0)

    def norm(value):
        return str(value).replace(str(out), '$RUNS').replace(str(lake), '$LAKE').replace(str(ROOT), '$VIVE_ROOT')

    def save():
        path = out / 'report.tmp'
        path.write_text(json.dumps(data, indent=2) + '\n')
        path.replace(out / 'report.json')

    def run(label, argv, *, cwd=ROOT, code=0):
        try:
            result = run_process(argv, cwd=cwd, timeout=180, env={**os.environ,
                'ASAN_OPTIONS': 'detect_leaks=1', 'UBSAN_OPTIONS': 'halt_on_error=1'})
        except subprocess.TimeoutExpired as error:
            data['commands'].append(dict(label=label, argv=[norm(v) for v in argv], cwd=norm(cwd),
                outcome='timeout', stdout=norm(error.output or ''), stderr=norm(error.stderr or '')))
            save()
            raise
        data['commands'].append(dict(label=label, argv=[norm(v) for v in argv], cwd=norm(cwd),
            exit_code=result.returncode, stdout=norm(result.stdout), stderr=norm(result.stderr)))
        save()
        assert result.returncode == code, (label, result.stdout, result.stderr)
        assert not result.stderr if code == 0 else not result.stdout and result.stderr
        return result.stdout if code == 0 else result.stderr

    def execute(label, program, entry, rows, output_count, detections=()):
        unchanged()
        run(label + '-check', [core / 'vive', 'check', program])
        directory = program.parent
        if detections:
            for row in rows:
                cases = directory / (row['id'] + '.json')
                cases.write_text(json.dumps([dict(bytes=list(bytes.fromhex(row['hex'])), inputs=row['inputs'],
                    ok=row['ok'], words=row['words'])]) + '\n')
                detected = row['id'] in detections
                reply = run(label + '-reference-' + row['id'],
                    [lake, 'env', 'lean', '--run', REFERENCE, program, entry, cases],
                    cwd=ROOT / 'core', code=1 if detected else 0)
                if detected:
                    assert 'expected' in reply and 'case 0:' in reply
                else:
                    assert json.loads(reply) == dict(cases=1, accepted=int(row['ok']), refused=int(not row['ok']),
                                                    unchanged_memory=1, allocations=0)
                data['observations'].append(dict(subject=label, receiver='reference', case=row['id'], detected=detected))
                data['wrong_reference_observations'] += 1
        else:
            cases = directory / 'cases.json'
            cases.write_text(json.dumps([dict(bytes=list(bytes.fromhex(row['hex'])), inputs=row['inputs'],
                ok=row['ok'], words=row['words']) for row in rows]) + '\n')
            reply = json.loads(run(label + '-reference',
                [lake, 'env', 'lean', '--run', REFERENCE, program, entry, cases], cwd=ROOT / 'core'))
            assert reply == dict(cases=len(rows), accepted=sum(r['ok'] for r in rows),
                refused=sum(not r['ok'] for r in rows), unchanged_memory=len(rows), allocations=0)
            data['observations'].append(dict(subject=label, receiver='reference', observed=reply))
            data['reference_observations'] += len(rows)
        generated = directory / 'generated.c'
        generated.write_text(run(label + '-export', [core / 'nativeC', 'export', program, entry, 'vive_window']))
        for mode, flags in MODES.items():
            binary = directory / mode
            run(label + '-' + mode + '-build', ['clang-18', '-std=c11', *flags,
                '-DOUTPUT_WORDS=' + str(output_count), '-I', ROOT / 'core/runtime',
                generated, FAMILY / 'observer.c', '-o', binary])
            for placement in ('left', 'right'):
                for row in rows:
                    actual = json.loads(run(label + '-' + mode + '-' + placement + '-' + row['id'],
                        [binary, row['hex'], *map(str, row['inputs']), placement]))
                    expected = dict(ok=row['ok'], words=row['words'])
                    assert (actual != expected) == (row['id'] in detections), (label, row, actual)
                    data['observations'].append(dict(subject=label, receiver='native', mode=mode,
                        placement=placement, case=row['id'], observed=actual, detected=row['id'] in detections))
                    counter = 'wrong_native_observations' if detections else 'native_observations'
                    data[counter] += 1
        save()

    save()
    try:
        run('clang-version', ['clang-18', '--version'])
        run('lean-version', [lake, 'env', 'lean', '--version'], cwd=ROOT / 'core')
        for provider_name, guard in (('provider.vive', False), (guards['provider'], True)):
            provider = FAMILY / provider_name
            run(provider_name + '-check', [core / 'vive', 'check', provider])
            interface = json.loads(run(provider_name + '-query', [core / 'declarations', provider]))
            data['providers'].append(dict(name=provider_name, source=provider.read_text(), interface=interface))
            for strategy in corpus['strategies']:
                for storage in corpus['storage']:
                    for entry in corpus['source_entries']:
                        label = ('guard-' if guard else '') + strategy + '-' + storage + '-' + entry
                        directory = out / label
                        directory.mkdir()
                        library = CoreLibrary(provider, interface, directory,
                            experimental_word_outcomes=True, experimental_byte_views=True)
                        checked = Checked(source, library)
                        assert checked.api()['profile'] == 'scalar-0-internal-byte-views'
                        options = dict(temporary_outputs=storage != 'ordinary', lazy_locals=storage == 'lazy')
                        text, mapping = (Emitter(checked, **options).program_export(entry) if strategy == 'inline'
                                         else emit_shared(checked, entry, **options))
                        assert text.count('private proc surface_byte_outcome_') == 1
                        assert all(1 <= m['core_line'] <= len(text.splitlines()) for m in mapping)
                        program = directory / 'program.vive'
                        program.write_text(text)
                        data['artifacts'].append(dict(subject=label, entry=entry, strategy=strategy, storage=storage,
                            provider=provider_name, core=norm(text), mapping=mapping, api=checked.api()))
                        rows = []
                        for row in corpus['cases']:
                            outcome = next(c for c in guards['cases'] if c['id'] == row['id']) if guard else row
                            words = outcome['words'] if entry == 'run' or not outcome['ok'] else [1]
                            rows.append({**row, 'ok': outcome['ok'], 'words': words})
                        execute(label, program, 'surface_export', rows, 4 if entry == 'run' else 1)
        for mutation in (None, *corpus['mutations']):
            label = 'manual' if mutation is None else mutation['id']
            directory = out / label
            directory.mkdir()
            (directory / 'provider.vive').write_bytes((FAMILY / 'provider.vive').read_bytes())
            text = (FAMILY / 'control.vive').read_text()
            if mutation is not None:
                assert mutation['replace'] in text
                text = text.replace(mutation['replace'], mutation['with_text'])
            program = directory / 'program.vive'
            program.write_text(text)
            data['artifacts'].append(dict(subject=label, core=text, mutation=mutation))
            execute(label, program, corpus['manual_entry'], corpus['cases'], 4,
                    () if mutation is None else mutation['detections'])
        unchanged()
        assert len(data['artifacts']) == 27
        assert (data['reference_observations'], data['native_observations']) == (225, 1350)
        assert (data['wrong_reference_observations'], data['wrong_native_observations']) == (18, 108)
        data['status'] = 'passed'
        save()
        print('PASS: 24 Source artifacts + manual control;225 Reference/1350 native;18/108 wrong-control observations')
    except BaseException:
        data['status'] = 'failed'
        save()
        raise


if __name__ == '__main__':
    main()
