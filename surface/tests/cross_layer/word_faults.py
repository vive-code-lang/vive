#!/usr/bin/env python3
"""Execute the frozen Fault/refusal/guard corpus without changing normal admission."""
import argparse
from importlib import import_module
import json
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT))
from surface.tests.fixtures.storage_replay import LAST_PYTHON
from surface.tests.retained_evidence.core_source import for_replay
from surface.tests.cross_layer.processes import run_process

HERE = ROOT / 'surface/tests/libraries/multi-output/admission'
CORE = ROOT / 'core'
controls = import_module('surface.tests.libraries.multi-output.admission.fault_controls')
MODES = {'O0': ['-O0'], 'O2': ['-O2'], 'sanitized': [
    '-O1', '-g', '-fsanitize=address,undefined', '-fno-sanitize-recover=all', '-fno-omit-frame-pointer']}


def projection(row):
    return {name: row[name] for name in ('inputs', 'ok', 'words')}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lake', type=Path, required=True)
    parser.add_argument('--core-tools-built-from', required=True)
    parser.add_argument('--artifacts', type=Path, required=True)
    args = parser.parse_args()
    lake, out = args.lake.absolute(), args.artifacts.resolve()
    out.mkdir(parents=True, exist_ok=False)

    def git(*argv):
        return subprocess.check_output(['git', *argv], cwd=ROOT, text=True).strip()

    pin, built = git('rev-parse', 'HEAD'), git('rev-parse', args.core_tools_built_from)
    guarded = ['core', 'surface/compiler', 'surface/tools', str(HERE.relative_to(ROOT)),
               str(Path(__file__).relative_to(ROOT)), 'surface/tests/cross_layer/WordFaultReference.lean',
               'surface/tests/cross_layer/processes.py']
    assert not git('status', '--porcelain', '--', *guarded) and not git('diff', built, pin, '--', 'core')
    corpus = json.loads((HERE / 'faults.json').read_text())
    data = dict(status='running', route='internal-word-fault-publication-v1', source_revision=pin, storage_compiler_revision=LAST_PYTHON,
        core_tools_built_from=built, source_dirty=False, oracle_freeze='3ee094f8', normal_admission=False,
        native_projection=['inputs', 'ok', 'words'], reference_chunk_subjects=8,
        reference_route='source-anchored-specialized-fault-symbols', commands=[], providers=[],
        subjects=[], runs=[], core_admissions=0, normal_refusals=0, reference_observations=0, native_observations=0,
        scope='Finite Fault/refusal/guard/publication gate. Native boolean ABI has no fault diagnostic. No normal admission, native proof, runtime performance or deployment claim.')

    def norm(value):
        return str(value).replace(str(out), '$RUNS').replace(str(lake), '$LAKE').replace(str(ROOT), '$VIVE_ROOT')

    def append(section, row):
        with (out / (section + '.jsonl')).open('a') as stream:
            stream.write(json.dumps(row) + '\n')

    data["fault_diagnostic"] = controls.FAULT_DIAGNOSTIC

    def save(stage, label='', complete=False):
        summary = {k: v for k, v in data.items() if k not in ('commands', 'providers', 'subjects', 'runs', 'scope')}
        summary.update(stage=stage, last_label=label, command_count=len(data['commands']), subjects=len(data['subjects']))
        temporary = out / 'progress.tmp'
        temporary.write_text(json.dumps(summary, indent=2) + '\n')
        temporary.replace(out / 'progress.json')
        if complete:
            temporary = out / 'report.tmp'
            temporary.write_text(json.dumps(data, indent=2) + '\n')
            temporary.replace(out / 'report.json')

    def run(label, argv, *, cwd=ROOT, code=0, stdin=None, c_output=False):
        try:
            result = run_process(argv, cwd=cwd, stdin=stdin, timeout=180,
                env={**os.environ, 'ASAN_OPTIONS': 'detect_leaks=1', 'UBSAN_OPTIONS': 'halt_on_error=1'})
        except subprocess.TimeoutExpired as error:
            row = dict(label=label, argv=[norm(a) for a in argv], outcome='timeout',
                partial_stdout=norm(error.stdout or ''), partial_stderr=norm(error.stderr or ''))
            data['commands'].append(row)
            append('commands', row)
            raise
        row = dict(label=label, argv=[norm(a) for a in argv], cwd=norm(cwd), exit_code=result.returncode,
                   stderr=norm(result.stderr))
        row.update(stdout_bytes=len(result.stdout.encode())) if c_output else row.update(stdout=norm(result.stdout))
        if stdin is not None:
            row['stdin'] = stdin
        data['commands'].append(row)
        append('commands', row)
        save('command', label)
        assert result.returncode == code, (label, result.stdout, result.stderr)
        assert not (result.stderr if code == 0 else result.stdout)
        return norm(result.stdout if code == 0 else result.stderr) if not c_output else result.stdout

    subjects = []
    save('starting')
    try:
        run('compiler-version', ['clang-18', '--version'])
        run('lean-version', [lake, 'env', 'lean', '--version'], cwd=CORE)
        for family in corpus['families']:
            name = family['id']
            directory = out / name
            directory.mkdir()
            provider, source = directory / 'provider.vive', directory / 'source.vive'
            family = dict(family, provider=for_replay(family['provider']))
            provider.write_text(family['provider'])
            source.write_text(family['source'])
            run(name + '-provider-check', [CORE / '.lake/build/bin/vive', 'check', provider])
            data['core_admissions'] += 1
            interface = directory / 'interface.json'
            interface.write_text(run(name + '-declarations', [CORE / '.lake/build/bin/declarations', provider]))
            record = dict(family=name, source=family['source'], program=family['provider'], interface=json.loads(interface.read_text()), normal=[])
            for action in ('check', 'inline', 'shared'):
                product = directory / ('normal-' + action + '.vive')
                mapping = product.with_suffix('.map.json')
                common = ['--core-library', provider, '--core-query', 'compiled', '--lake', lake]
                argv = ([ROOT / 'surface/vive', 'check', source, *common] if action == 'check' else
                    [ROOT / 'surface/vive', 'emit-core-export', source, '--entry', 'run', '--calls', action,
                     '--output', product, '--map', mapping, *common])
                reply = json.loads(run(name + '-normal-' + action, argv, code=2))
                assert reply['diagnostic']['code'] == 'S_LIBRARY' and not product.exists() and not mapping.exists()
                record['normal'].append(dict(action=action, reply=reply, absent_outputs=[norm(product), norm(mapping)]))
                data['normal_refusals'] += 1
            data['providers'].append(record)
            append('providers', record)
            for storage, calls in [(s, c) for s in ('ordinary', 'temporary', 'lazy') for c in ('inline', 'shared')] + [('manual', 'core')]:
                for entry in ('run', 'ignore'):
                    subject = '-'.join((name, storage, calls, entry))
                    place = directory / '-'.join((storage, calls, entry))
                    place.mkdir()
                    program = place / 'program.vive'
                    width = 1 if entry == 'ignore' else family['width']
                    if storage == 'manual':
                        program.write_text(controls.manual(family, entry))
                        reply = None
                    else:
                        reply = json.loads(run(subject + '-emit', [sys.executable, HERE.parent / 'emit.py', source,
                            '--provider', provider, '--interface', interface, '--entry', entry, '--calls', calls,
                            '--storage', storage, '--output', program]))
                        assert reply['status'] == 'experimental-structured-word-emission' and reply['public_admission'] is False
                        assert reply['source'] == family['source'] and reply['inputs'] == family['inputs'] and reply['outputs'] == width
                        assert reply['mappings'] == json.loads(program.with_suffix('.map.json').read_text()) and reply['mappings']
                    run(subject + '-check', [CORE / '.lake/build/bin/vive', 'check', program])
                    data['core_admissions'] += 1
                    record = dict(subject=subject, family=name, storage=storage, calls=calls, entry=entry, path=norm(program),
                        procedure='observe' if storage == 'manual' else 'surface_export', inputs=family['inputs'], outputs=width,
                        cases=[c for c in family['cases'] if c['entry'] == entry], program=program.read_text(), reply=reply,
                        observer=controls.native_observer(family['inputs'], width))
                    data['subjects'].append(record)
                    append('subjects', record)
                    subjects.append((record, program))
        assert len(subjects) == 224 and data['core_admissions'] == 240 and data['normal_refusals'] == 48
        for offset in range(0, len(subjects), 8):
            chunk = subjects[offset:offset + 8]
            manifest = out / ('reference-' + str(offset // 8) + '.json')
            manifest.write_text(json.dumps([dict(subject=s['subject'], path=str(p), entry=s['procedure'],
                cases=[c['inputs'] for c in s['cases']]) for s, p in chunk], indent=2) + '\n')
            rows = [json.loads(line) for line in run('reference-' + str(offset // 8), [lake, 'env', 'lean', '--run',
                ROOT / 'surface/tests/cross_layer/WordFaultReference.lean', manifest], cwd=CORE).splitlines()]
            assert [row['subject'] for row in rows] == [s['subject'] for s, _ in chunk]
            for (subject, _), row in zip(chunk, rows):
                provider = '$RUNS/' + subject['family'] + '/provider.vive'
                family = next(f for f in corpus['families'] if f['id'] == subject['family'])
                controls.validate_fault_sites(family, row['fault_sites'], provider)
                assert row['observed'] == [controls.reference_answer(c, provider, row['fault_sites'])
                                          for c in subject['cases']], (subject['subject'], row)
                receipt = dict(subject=subject['subject'], receiver='reference', fault_sites=row['fault_sites'], observed=row['observed'])
                data['runs'].append(receipt)
                append('runs', receipt)
                data['reference_observations'] += len(row['observed'])
        for subject, program in subjects:
            name, place = subject['subject'], program.parent
            c_source = run(name + '-export', [CORE / '.lake/build/bin/nativeC', 'export', program,
                subject['procedure'], 'vive_arguments'], c_output=True)
            (place / 'generated.c').write_text(c_source)
            (place / 'observer.c').write_text(subject['observer'])
            tape = ''.join(' '.join(map(str, c['inputs'])) + '\n' for c in subject['cases'])
            for mode, flags in MODES.items():
                binary = place / mode
                run(name + '-' + mode + '-build', ['clang-18', '-std=c11', *flags, '-I', CORE / 'runtime',
                    place / 'generated.c', place / 'observer.c', '-o', binary])
                rows = [json.loads(line) for line in run(name + '-' + mode, [binary, '--batch'], stdin=tape).splitlines()]
                assert rows == [projection(c) for c in subject['cases']], (name, mode, rows)
                assert all(set(row) == {'inputs', 'ok', 'words'} for row in rows)
                receipt = dict(subject=name, receiver='native', mode=mode, observed=rows)
                data['runs'].append(receipt)
                append('runs', receipt)
                data['native_observations'] += len(rows)
        assert (data['reference_observations'], data['native_observations']) == (840, 2520)
        assert git('rev-parse', 'HEAD') == pin and not git('status', '--porcelain', '--', *guarded)
        data['status'] = 'passed'
        save('complete', complete=True)
        print('PASS:840 Reference/2520 native Fault/refusal/guard observations; normal admission closed')
    except BaseException:
        data['status'] = 'failed'
        save('failed', complete=True)
        raise


if __name__ == '__main__':
    main()
