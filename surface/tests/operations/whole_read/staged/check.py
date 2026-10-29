#!/usr/bin/env python3
"""Qualify explicit staged calls against independent frozen observations."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
CORE = ROOT / 'core'
PROFILES = {'clang_O0': ['-O0'], 'clang_O2': ['-O2'],
            'sanitized': ['-O1', '-g', '-fsanitize=address,undefined',
                          '-fno-sanitize-recover=all', '-fno-omit-frame-pointer']}
ENVIRONMENT = {'ASAN_OPTIONS': 'detect_leaks=1', 'UBSAN_OPTIONS': 'halt_on_error=1'}


def main():
    if not __debug__:
        raise SystemExit('qualification requires assertions')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifacts', type=Path, required=True)
    parser.add_argument('--lake', type=Path, required=True)
    parser.add_argument('--core-tools-built-from', required=True)
    args = parser.parse_args()
    out = args.artifacts.resolve(); out.mkdir(parents=True, exist_ok=False)
    lake = args.lake.absolute()
    revision = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()
    tools = subprocess.check_output(['git', 'rev-parse', args.core_tools_built_from], cwd=ROOT, text=True).strip()
    assert revision == tools, 'qualify matching committed sources and tools'
    status = ['git', 'status', '--porcelain', '--', str(HERE.relative_to(ROOT)), 'core',
              'surface/tests/results/Reference.lean']
    assert not subprocess.check_output(status, cwd=ROOT, text=True).strip()
    corpus = json.loads((HERE / 'cases.json').read_text())
    report = dict(status='running', source_revision=revision, core_tools_built_from=tools,
                  working_changes=[], route='hand-Core staged driver', surface_client=False,
                  physical_adapter=False, environment=ENVIRONMENT, commands=[], observations={},
                  refusals=[], limits=corpus['limits'])

    def save():
        temporary = out / 'report.tmp'
        temporary.write_text(json.dumps(report, indent=2) + '\n'); temporary.replace(out / 'report.json')

    def run(label, argv, expected=0, export=False):
        proc = subprocess.run(list(map(str, argv)), cwd=CORE, text=True, capture_output=True,
                              timeout=180, env={**os.environ, **ENVIRONMENT})
        norm = lambda s: s.replace(str(out), '$RUNS').replace(str(lake), '$LAKE').replace(str(ROOT), '$VIVE_ROOT')
        row = dict(label=label, argv=[norm(str(a)) for a in argv], exit_code=proc.returncode,
                   stdout=norm(proc.stdout), stderr=norm(proc.stderr))
        if export:
            row.update(stdout='Generated C remains outside Git.', stdout_bytes=len(proc.stdout.encode()))
        report['commands'].append(row); save()
        assert proc.returncode == expected, (label, proc.stdout, proc.stderr)
        if expected == 0:
            assert not proc.stderr, (label, proc.stderr)
        else:
            assert proc.stderr and not proc.stdout
        return proc.stdout if expected == 0 else proc.stderr

    save()
    try:
        cc = shutil.which('clang'); assert cc, 'Clang is required'
        run('clang-version', [cc, '--version'])
        base = (CORE / 'bench/resource/owned-read/protocol.vive').read_text()
        authored = (HERE / 'driver.vive.inc').read_text()
        controls = {c['id']: c for c in corpus['policy_controls']}
        counts = dict(reference=0, native=0, mutant_reference=0, mutant_native=0)
        for variant in ('baseline', *controls):
            directory = out / variant; directory.mkdir()
            provider, driver = base, authored
            if variant == 'mislabel-retirement':
                assert driver.count('set route 3') == 1
                driver = driver.replace('set route 3', 'set route 2')
            elif variant == 'write-before-target-validation':
                marker = '  unpack source p data\n  call matches p n else wrong'
                assert provider.count(marker) == 1
                provider = provider.replace(marker, '  unpack source p data\n  set written value\n'
                    '  buffer.exchange data 0 written else wrong\n  call matches p n else wrong')
            path = directory / 'protocol.vive'
            path.write_text(provider + '\n' + driver)
            (directory / 'client.vive').write_text((HERE / 'client.vive').read_text())
            run(variant + '-check', [CORE / '.lake/build/bin/vive', 'check', path])
            reference = run(variant + '-reference', [lake, 'env', 'lean', '--run',
                ROOT / 'surface/tests/results/Reference.lean', path, 'fixture_observe',
                *[','.join(map(str, c['inputs'])) for c in corpus['cases']]])
            rows = [json.loads(line) for line in reference.splitlines()]
            assert len(rows) == len(corpus['cases'])

            def check_words(case, words):
                if variant == 'baseline':
                    assert words == case['words'], (variant, case, words)
                else:
                    control = controls[variant]
                    field = corpus['outputs'].index(control['required_difference'])
                    assert len(words) == len(case['words'])
                    assert all(a == b for i, (a, b) in enumerate(zip(words, case['words'])) if i != field)
                    if case['id'] == control['case']:
                        assert words[field] != case['words'][field], (variant, 'control did not distinguish')

            for row, case in zip(rows, corpus['cases']):
                assert row['ok'] is True and row['fault'] is None and row['inputs'] == case['inputs']
                check_words(case, row['words'])
            report['observations'][variant + '-reference'] = rows
            counts['reference' if variant == 'baseline' else 'mutant_reference'] += len(rows)
            generated = run(variant + '-native-export', [CORE / '.lake/build/bin/nativeC', 'export',
                path, 'fixture_observe', 'vive_staged_observe'], export=True)
            (directory / 'generated.c').write_text(generated)
            for profile, flags in PROFILES.items():
                binary = directory / profile
                run(variant + '-' + profile + '-build', [cc, '-std=c11', *flags, '-I', CORE / 'runtime',
                    '-I', directory, HERE / 'observer.c', '-o', binary])
                observations = []
                for denied in ((0, 1) if variant == 'baseline' else (0,)):
                    for case in corpus['cases']:
                        actual = json.loads(run(variant + '-' + profile + '-' + case['id'] + '-' + str(denied),
                            [binary, *case['inputs'], denied]))
                        if denied:
                            assert actual == corpus['allocation_denial'], (case, actual)
                        else:
                            assert {k: v for k, v in actual.items() if k != 'words'} == corpus['native_success']
                            check_words(case, actual['words'])
                            corresponding = rows[[c['id'] for c in corpus['cases']].index(case['id'])]
                            assert actual['words'] == corresponding['words']
                        observations.append(dict(case=case['id'], denied=denied, observed=actual))
                report['observations'][variant + '-' + profile] = observations
                counts['native' if variant == 'baseline' else 'mutant_native'] += len(observations)
            save()
        for case in corpus['misuse_controls']:
            directory = out / case['id']; directory.mkdir()
            assert authored.count(case['old']) == 1
            path = directory / 'protocol.vive'
            path.write_text(base + '\n' + authored.replace(case['old'], case['new']))
            (directory / 'client.vive').write_text((HERE / 'client.vive').read_text())
            diagnostic = run(case['id'] + '-check', [CORE / '.lake/build/bin/vive', 'check', path], 1)
            run(case['id'] + '-export', [CORE / '.lake/build/bin/nativeC', 'export', path,
                                      'fixture_observe', 'vive_staged_observe'], 1)
            report['refusals'].append(dict(id=case['id'], diagnostic=diagnostic.replace(str(out), '$RUNS')))
        assert not subprocess.check_output(status, cwd=ROOT, text=True).strip()
        assert subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip() == revision
        report.update(status='passed', counts=counts); save()
        print('PASS: hand-Core staged observations', counts, 'and three misuse controls')
    except BaseException:
        report['status'] = 'failed'; save(); raise


if __name__ == '__main__':
    main()
