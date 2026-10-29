#!/usr/bin/env python3
"""Run six frozen observations through the ordinary Core file/socket control.

This is a lower-layer native control, not Surface stored-owner admission. The
independent model's intermediate frames and inline cases are not claimed here.
"""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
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
        str(HERE.relative_to(ROOT)), 'surface/compiler', 'core'], cwd=ROOT, text=True).strip()
    corpus = json.loads((HERE / 'native-cases.json').read_text())
    report = dict(status='running', source_revision=revision, core_tools_built_from=built,
                  working_changes=[], route='ordinary Core control; no Surface storage lowering',
                  source_paths=[str(p.relative_to(ROOT)) for p in (
                      PEER / 'client.vive', PEER / 'choice.vive', PEER / 'handles.vive',
                      PEER / 'provider.c', PEER / 'host.c', PEER / 'allocations.h')],
                  commands=[], runs=[], limits=corpus['limits'])

    def normalize(text):
        return text.replace(str(out), '$RUNS').replace(str(lake), '$LAKE').replace(str(ROOT), '$VIVE_ROOT')

    def save():
        (out / 'report.json').write_text(json.dumps(report, indent=2) + '\n')

    def run(label, argv, stdin=None, emission=False):
        result = subprocess.run([str(x) for x in argv], cwd=ROOT, input=stdin,
            capture_output=True, text=True, timeout=120,
            env={**os.environ, 'ASAN_OPTIONS': 'detect_leaks=1', 'UBSAN_OPTIONS': 'halt_on_error=1'})
        row = dict(label=label, argv=[normalize(str(x)) for x in argv], exit_code=result.returncode,
                   stderr=normalize(result.stderr))
        if emission:
            row['stdout_bytes'] = len(result.stdout.encode())
        else:
            row['stdout'] = normalize(result.stdout)
        if stdin is not None: row['stdin'] = stdin
        report['commands'].append(row)
        save()
        assert result.returncode == 0, (label, result.stdout, result.stderr)
        assert not result.stderr, (label, result.stderr)
        return result.stdout

    try:
        run('clang-version', ['clang-18', '--version'])
        interfaces = []
        for engine in ('interpreted', 'compiled'):
            data = json.loads(run('provider-' + engine, [ROOT / 'surface/vive', 'core-api',
                PEER / 'client.vive', '--core-query', engine, '--lake', lake]))
            declarations = {p['name']: p for p in data['procedures']}
            assert 'produce' not in declarations and 'singleton' not in declarations
            choose = declarations['choose']
            assert choose['params'] == ['L', 'R']
            assert [(f['name'], f['entry'], f['ok'], f['err']) for f in choose['formals']] == [
                ('choice', True, False, False), ('first', False, True, False), ('second', False, False, True)]
            for name in ('left_choice', 'right_choice'):
                assert [(f['entry'], f['ok'], f['err']) for f in declarations[name]['formals']] == [
                    (True, False, True), (False, True, False)]
            assert all(n['resource'] and not n['constructible'] and not n['hostOwned'] for n in data['nominals'])
            interfaces.append(data)
        assert interfaces[0] == interfaces[1]
        report['declarations_agree'] = True
        source = (PEER / 'client.vive').read_text()
        mutation = corpus['mutation']
        assert source.count(mutation['old']) == 1
        inputs = ''.join(' '.join(map(str, c['input'])) + '\n' for c in corpus['cases'])
        expected = [c['expected'] for c in corpus['cases']]
        for variant in ('baseline', mutation['id']):
            directory = out / variant
            directory.mkdir()
            candidate = PEER / 'client.vive'
            if variant != 'baseline':
                candidate = directory / 'client.vive'
                changed = source.replace(mutation['old'], mutation['new'])
                for name in ('choice.vive', 'handles.vive'):
                    changed = changed.replace('import ' + name, 'import ' + os.path.relpath(PEER / name, directory))
                candidate.write_text(changed)
            run(variant + '-check', [CORE / '.lake/build/bin/vive', 'check', candidate])
            emitted = run(variant + '-export', [CORE / '.lake/build/bin/nativeC', 'export', candidate,
                'escape_two', 'vive_escape_two', '--trust-foreign-module', PEER / 'handles.vive'], emission=True)
            (directory / 'generated.c').write_text(emitted)
            carrier = re.search(r'typedef struct \{\s*vv_buffer f0;\s*vv_buffer f1;\s*} (vv_type_\d+);', emitted)
            assert carrier, 'expected the ordinary two-buffer carrier'
            for mode, flags in MODES.items():
                binary = directory / mode
                run(variant + '-' + mode + '-build', ['clang-18', '-std=c11', *flags,
                    '-DCARRIER=' + carrier[1], '-I', CORE / 'runtime', '-I', directory,
                    PEER / 'host.c', PEER / 'provider.c', '-o', binary])
                observed = [list(map(int, line.split())) for line in
                            run(variant + '-' + mode + '-run', [binary], inputs).splitlines()]
                assert len(observed) == len(expected)
                different = [c['id'] for c, actual, want in zip(corpus['cases'], observed, expected, strict=True) if actual != want]
                assert different == ([] if variant == 'baseline' else mutation['changed_cases'])
                if variant != 'baseline':
                    # Only the result word changes. Custody, allocation and
                    # refusal sentinels must not excuse the wrong value.
                    assert all(actual[:1] + actual[2:] == want[:1] + want[2:]
                               for actual, want in zip(observed, expected, strict=True))
                report['runs'].append(dict(variant=variant, mode=mode, observations=observed,
                                            mismatched_cases=different))
        report.update(status='passed', native_observations=18, mutation_observations=18,
                      wrong_values_detected=12, reference_execution=False, surface_storage_admission=False)
        save()
        print('PASS: two checked query engines; 18 native observations; 12 wrong-value detections across 18 control calls')
    except BaseException:
        report['status'] = 'failed'
        save()
        raise


if __name__ == '__main__':
    main()
