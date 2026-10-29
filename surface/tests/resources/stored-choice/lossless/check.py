#!/usr/bin/env python3
"""Qualify the frozen lossless native histories without a scalar error adapter."""
import argparse
import json
import os
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
CORE = ROOT / 'core'
PEER = CORE / 'bench/resource/escaping-choice'
MODES = {'O0': ['-O0'], 'O2': ['-O2'],
         'sanitized': ['-O1', '-g', '-fsanitize=address,undefined', '-fno-sanitize-recover=all']}
VARIANTS = {'original': 0, 'second-value-256': 1, 'second-refuses': 2}


def decode(line):
    fields = line.split()
    assert len(fields) == 13
    raw = list(map(int, fields[:-1]))
    returned, tag, payload = raw[:3]
    assert returned in (0, 1)
    if returned:
        assert tag in (0, 1)
        kind = 'ok' if tag == 0 else 'err'
    else:
        assert tag == payload == 2**64 - 1, 'trap published a result'
        kind, payload = 'trap', None
    return dict(kind=kind, payload=payload, allocation_and_io=raw[3:],
                events=[] if fields[-1] == '-' else fields[-1].split(','))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifacts', type=Path, required=True)
    parser.add_argument('--lake', type=Path, required=True)
    parser.add_argument('--core-tools-built-from', required=True)
    args = parser.parse_args()
    out = args.artifacts.resolve()
    out.mkdir(parents=True, exist_ok=False)
    lake = args.lake.absolute()
    revision = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()
    built = subprocess.check_output(['git', 'rev-parse', args.core_tools_built_from], cwd=ROOT, text=True).strip()
    assert revision == built
    assert not subprocess.check_output(['git', 'status', '--porcelain', '--',
        'surface/compiler', 'surface/tools', str(HERE.relative_to(ROOT)), 'core'], cwd=ROOT, text=True).strip()
    corpus = json.loads((HERE / 'cases.json').read_text())
    inputs = ''.join(' '.join(map(str, c['input'] + [VARIANTS[c.get('provider_variant', 'original')]])) + '\n'
                     for c in corpus['cases'])
    expected = [c['expected'] for c in corpus['cases']]
    report = dict(status='running', source_revision=revision, core_tools_built_from=built,
        working_changes=[], commands=[], runs=[], source_files=[str((HERE / name).relative_to(ROOT))
            for name in ('cases.json', 'client.vive', 'provider.vive', 'control.vive', 'host.c', 'provider.c')],
        route='public Surface CLI and independent manual Core control; direct tag/payload ABI',
        native_execution=True, reference_execution=False, new_syntax_admission=False,
        limits=corpus['limits'])

    def norm(text):
        return text.replace(str(out), '$RUNS').replace(str(lake), '$LAKE').replace(str(ROOT), '$VIVE_ROOT')

    def save():
        (out / 'report.json').write_text(json.dumps(report, indent=2) + '\n')

    def run(label, argv, stdin=None, emission=False):
        try:
            process = subprocess.run([str(a) for a in argv], cwd=ROOT, input=stdin,
                capture_output=True, text=True, timeout=180,
                env={**os.environ, 'ASAN_OPTIONS': 'detect_leaks=1', 'UBSAN_OPTIONS': 'halt_on_error=1'})
        except subprocess.TimeoutExpired:
            report['commands'].append(dict(label=label, argv=[norm(str(a)) for a in argv],
                                            outcome='timeout', timeout_seconds=180))
            save()
            raise
        row = dict(label=label, argv=[norm(str(a)) for a in argv], exit_code=process.returncode,
                   stderr=norm(process.stderr))
        if emission: row['stdout_bytes'] = len(process.stdout.encode())
        else: row['stdout'] = norm(process.stdout)
        if stdin is not None: row['stdin'] = stdin
        report['commands'].append(row)
        save()
        assert process.returncode == 0 and not process.stderr, (label, process.stdout, process.stderr)
        return process.stdout

    def surface(action, *extra):
        return [ROOT / 'surface/vive', action, HERE / 'client.vive', '--core-library', HERE / 'provider.vive',
                '--core-query', 'compiled', '--lake', lake, *extra]

    try:
        run('clang-version', ['clang-18', '--version'])
        checked = json.loads(run('surface-check', surface('check')))
        assert checked['status'] == 'checked' and checked['core_admission'] == 'not-run'
        for strategy in ('inline', 'shared', 'core'):
            directory = out / strategy
            directory.mkdir()
            source, entry = HERE / 'control.vive', 'observe'
            if strategy != 'core':
                source, entry = directory / 'emitted.vive', 'surface_export'
                mapping = directory / 'mapping.json'
                run(strategy + '-emit', surface('emit-core-export', '--entry', 'run', '--calls', strategy,
                                               '--output', source, '--map', mapping))
                assert json.loads(mapping.read_text())['mappings']
            run(strategy + '-core-check', [CORE / '.lake/build/bin/vive', 'check', source])
            c = run(strategy + '-export', [CORE / '.lake/build/bin/nativeC', 'export', source, entry,
                'vive_observe', '--trust-foreign-module', PEER / 'handles.vive',
                '--trust-foreign-module', HERE / 'provider.vive'], emission=True)
            (directory / 'generated.c').write_text(c)
            for mode, flags in MODES.items():
                binary = directory / mode
                label = strategy + '-' + mode
                run(label + '-build', ['clang-18', '-std=c11', *flags, '-I', CORE / 'runtime',
                    '-I', PEER, '-I', directory, HERE / 'host.c', HERE / 'provider.c', '-o', binary])
                observed = [decode(line) for line in run(label + '-run', [binary], stdin=inputs).splitlines()]
                assert observed == expected, [(case['id'], actual, want)
                    for case, actual, want in zip(corpus['cases'], observed, expected, strict=True) if actual != want]
                report['runs'].append(dict(strategy=strategy, mode=mode, observations=observed))
        assert len(report['runs']) == 9
        report.update(status='passed', cases=len(expected), native_observations=9*len(expected),
                      ordinary_errors_observed=True, zero_error_distinguished=True, traps_unpublished=True)
        save()
        print(f'PASS: {9*len(expected)} direct-ABI observations; 31 histories, two Surface strategies and manual Core')
    except BaseException:
        report['status'] = 'failed'
        save()
        raise


if __name__ == '__main__':
    main()
