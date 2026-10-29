#!/usr/bin/env python3
"""Actual public Surface -> Core -> native stored-choice control, no new syntax."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
CORE = ROOT / 'core'
PEER = CORE / 'bench/resource/escaping-choice'
MODES = {'O0': ['-O0'], 'O2': ['-O2'],
         'sanitized': ['-O1', '-g', '-fsanitize=address,undefined', '-fno-sanitize-recover=all']}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifacts', required=True, type=Path)
    parser.add_argument('--lake', required=True, type=Path)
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
    native = json.loads((HERE / corpus['native_base']).read_text())
    source = (HERE / 'client.vive').read_text()
    provider = HERE / 'provider.vive'
    inputs = ''.join(' '.join(map(str, c['input'])) + '\n' for c in native['cases'])
    report = dict(status='running', source_revision=revision, core_tools_built_from=built,
        working_changes=[], route='normal Surface CLI through existing opaque owner profile',
        source_files=[str((HERE / p).relative_to(ROOT)) for p in ('client.vive', 'provider.vive', 'entry.vive.inc')],
        commands=[], runs=[], refusals=[], native_execution=True, reference_execution=False,
        general_stored_sum_admission=False, limits=corpus['limits'])

    def norm(text):
        return text.replace(str(out), '$RUNS').replace(str(lake), '$LAKE').replace(str(ROOT), '$VIVE_ROOT')

    def save():
        (out / 'report.json').write_text(json.dumps(report, indent=2) + '\n')

    def run(label, argv, expected=0, stdin=None, emission=False):
        process = subprocess.run([str(a) for a in argv], cwd=ROOT, input=stdin,
            capture_output=True, text=True, timeout=180,
            env={**os.environ, 'ASAN_OPTIONS': 'detect_leaks=1', 'UBSAN_OPTIONS': 'halt_on_error=1'})
        row = dict(label=label, argv=[norm(str(a)) for a in argv], exit_code=process.returncode,
                   stderr=norm(process.stderr))
        if emission: row['stdout_bytes'] = len(process.stdout.encode())
        else: row['stdout'] = norm(process.stdout)
        if stdin is not None: row['stdin'] = stdin
        report['commands'].append(row)
        save()
        assert process.returncode == expected, (label, process.stdout, process.stderr)
        assert not (process.stderr if expected == 0 else process.stdout), label
        return process.stdout if expected == 0 else process.stderr

    def surface(action, candidate, *extra):
        return [ROOT / 'surface/vive', action, candidate, '--core-library', provider,
                '--core-query', 'compiled', '--lake', lake, *extra]

    try:
        run('clang-version', ['clang-18', '--version'])
        for case in corpus['variants']:
            variant = case['id']
            directory = out / variant
            directory.mkdir()
            text = source
            if 'old' in case:
                assert text.count(case['old']) == 1
                text = text.replace(case['old'], case['new'])
            if 'prefix' in case:
                text = text.replace(';', ';\n' + case['prefix'], 1)
            candidate = directory / 'client.vive'
            candidate.write_text(text)
            checked = json.loads(run(variant + '-surface-check', surface('check', candidate)))
            assert checked['status'] == 'checked' and checked['core_admission'] == 'not-run'
            for strategy in corpus['strategies']:
                work = directory / strategy
                work.mkdir()
                emitted = work / 'emitted.vive'
                mapping = work / 'mapping.json'
                run(variant + '-' + strategy + '-emit', surface('emit-core-export', candidate,
                    '--entry', 'run', '--calls', strategy, '--output', emitted, '--map', mapping))
                assert json.loads(mapping.read_text())['mappings']
                entry = work / 'entry.vive'
                entry.write_text((HERE / 'entry.vive.inc').read_text())
                run(variant + '-' + strategy + '-core', [CORE / '.lake/build/bin/vive', 'check', entry])
                c = run(variant + '-' + strategy + '-export', [CORE / '.lake/build/bin/nativeC', 'export',
                    entry, 'escape_two', 'vive_escape_two', '--trust-foreign-module', PEER / 'handles.vive'], emission=True)
                (work / 'generated.c').write_text(c)
                carrier = re.search(r'typedef struct \{\s*vv_buffer f0;\s*vv_buffer f1;\s*} (vv_type_\d+);', c)
                assert carrier, 'expected ordinary two-buffer Choice storage'
                for mode, flags in MODES.items():
                    label = variant + '-' + strategy + '-' + mode
                    binary = work / mode
                    run(label + '-build', ['clang-18', '-std=c11', *flags, '-DCARRIER=' + carrier[1],
                        '-I', CORE / 'runtime', '-I', work, PEER / 'host.c', PEER / 'provider.c', '-o', binary])
                    observed = [list(map(int, line.split())) for line in run(label + '-run', [binary], stdin=inputs).splitlines()]
                    assert len(observed) == len(native['cases'])
                    different = []
                    for item, actual in zip(native['cases'], observed, strict=True):
                        expected = item['expected']
                        if actual != expected: different.append(item['id'])
                        if variant == 'trap-with-two-held' and item['id'] in case['trap_cases']:
                            assert actual == [0, 2**64-1, *expected[2:]], (label, item, actual)
                        elif variant == 'same-type-wrong-value' and item['id'] in case['changed_cases']:
                            assert actual[1] != expected[1] and actual[:1] + actual[2:] == expected[:1] + expected[2:]
                        else:
                            assert actual == expected, (label, item, actual)
                    wanted = case.get('trap_cases', case.get('changed_cases', []))
                    assert different == wanted, (label, different, wanted)
                    report['runs'].append(dict(variant=variant, strategy=strategy, mode=mode,
                                                observations=observed, changed_cases=different))
        for case in corpus['rejections']:
            assert source.count(case['old']) == 1
            candidate = out / (case['id'] + '.vive')
            candidate.write_text(source.replace(case['old'], case['new']))
            result = json.loads(run(case['id'], surface('check', candidate), expected=2))
            assert result['status'] == 'rejected' and result['diagnostic']['code'] == case['code']
            report['refusals'].append(dict(id=case['id'], diagnostic=result['diagnostic']))
        report.update(status='passed', baseline_observations=36, wrong_value_control_calls=36,
                      wrong_values_detected=24, trap_control_calls=36, two_held_traps=24)
        save()
        print('PASS: 108 Surface/Core/native observations across two lowering strategies; four source refusals')
    except BaseException:
        report['status'] = 'failed'
        save()
        raise


if __name__ == '__main__':
    main()
