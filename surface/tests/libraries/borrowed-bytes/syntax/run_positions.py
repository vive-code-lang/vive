"""Replay frozen position histories through real Source/Core/reference/native tools."""
import argparse
from importlib import import_module
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
sys.path.insert(0, str(ROOT))
from surface.tests.cross_layer.processes import run_process
faults = import_module('surface.tests.libraries.multi-output.admission.fault_controls')

CORE = ROOT / 'core/.lake/build/bin'
MODES = {'O0': ['-O0'], 'O2': ['-O2'], 'sanitized': [
    '-O1', '-g', '-fsanitize=address,undefined', '-fno-sanitize-recover=all',
    '-fno-omit-frame-pointer']}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--phase', choices=('baseline', 'candidate'), required=True)
    parser.add_argument('--lake', type=Path, required=True)
    parser.add_argument('--core-tools-built-from', required=True)
    parser.add_argument('--freeze', required=True)
    parser.add_argument('--fault-freeze', required=True)
    parser.add_argument('--control-freeze', required=True)
    parser.add_argument('--artifacts', type=Path, required=True)
    args = parser.parse_args()
    out, lake = args.artifacts.resolve(), args.lake.resolve()
    out.mkdir(parents=True, exist_ok=False)

    def git(*argv):
        return subprocess.check_output(['git', *argv], cwd=ROOT, text=True).strip()

    revision, build = git('rev-parse', 'HEAD'), git('rev-parse', args.core_tools_built_from)
    guarded = ['core', 'surface/compiler', 'surface/tools', str(HERE.relative_to(ROOT))]

    def unchanged():
        assert git('rev-parse', 'HEAD') == revision, 'HEAD changed during qualification'
        assert not git('status', '--porcelain', '--', *guarded), 'guarded source changed'

    unchanged()
    assert not git('diff', build, revision, '--', 'core'), 'Core differs from actual build'
    freezes = {}
    for ref, paths in (
        (args.freeze, [HERE / 'literal-positions.json', HERE / 'literal-ordering.json',
                       HERE.parent / 'window-outcomes/provider.vive']),
        (args.fault_freeze, [HERE / 'position-faults.json']),
        (args.control_freeze, [HERE / 'position-controls.json', HERE / 'position-controls.vive'])):
        frozen = git('rev-parse', ref)
        for path in paths:
            relative = str(path.relative_to(ROOT))
            assert subprocess.check_output(['git', 'show', frozen + ':' + relative], cwd=ROOT) == path.read_bytes()
            freezes[relative] = frozen
    report = dict(status='running', route='literal-position-runtime-v1', phase=args.phase,
        source_revision=revision, core_tools_built_from=build, freezes=freezes,
        fault_diagnostic=faults.FAULT_DIAGNOSTIC,
        commands=[], artifacts=[], observations=[], core_admissions=0,
        source_reference_observations=0, source_native_observations=0,
        manual_reference_observations=0, manual_native_observations=0, observer_checks=0,
        limits='Finite checked Source and independent Core histories only. Pure Reference models '
               'do not observe foreign traces;native checks those separately. No timing, '
               'deployment,whole-agent token or native-refinement claim.')

    def norm(value):
        return str(value).replace(str(out), '$RUNS').replace(str(lake), '$LAKE').replace(str(ROOT), '$VIVE_ROOT')

    def save():
        temp = out / 'report.tmp'
        temp.write_text(norm(json.dumps(report, indent=2)) + '\n')
        temp.replace(out / 'report.json')

    def run(label, argv, code=0, cwd=ROOT):
        try:
            result = run_process(argv, cwd=cwd, timeout=180, env={**os.environ,
                'ASAN_OPTIONS': 'detect_leaks=1', 'UBSAN_OPTIONS': 'halt_on_error=1'})
        except subprocess.TimeoutExpired as error:
            report['commands'].append(dict(label=label, argv=list(map(norm, argv)), cwd=norm(cwd),
                outcome='timeout', stdout=norm(error.stdout or ''), stderr=norm(error.stderr or '')))
            save()
            raise
        report['commands'].append(dict(label=label, argv=list(map(norm, argv)), cwd=norm(cwd),
            exit_code=result.returncode, stdout=norm(result.stdout), stderr=norm(result.stderr)))
        save()
        assert result.returncode == code, (label, result.stdout, result.stderr)
        assert not result.stderr if code == 0 else not result.stdout
        return result.stdout if code == 0 else result.stderr

    def admit(label, program):
        run(label + '-Core-check', [CORE / 'vive', 'check', program])
        report['core_admissions'] += 1

    def emit(label, directory, source, provider, entry, strategy):
        directory.mkdir()
        program, mapping = directory / 'program.vive', directory / 'program.map.json'
        common = ['--core-library', provider, '--core-query', 'compiled', '--lake', lake]
        api = json.loads(run(label + '-api', [ROOT / 'surface/vive', 'api', source,
                                              '--entry', entry, *common]))
        assert api['profile'] == 'scalar-0-readonly-bytes'
        assert run(label + '-emit', [ROOT / 'surface/vive', 'emit-core-export', source,
            '--entry', entry, '--calls', strategy, '--output', program, '--map', mapping, *common]) == ''
        admit(label, program)
        report['artifacts'].append(dict(subject=label, kind='source', source=source.read_text(),
            provider=provider.read_text(), api=api, core=norm(program.read_text()),
            mapping=json.loads(mapping.read_text())))
        return program

    def reference(label, program, entry, rows, kind, provider):
        cases = program.parent / (label + '-cases.json')
        cases.write_text(json.dumps([dict(id=r['id'], bytes=list(bytes.fromhex(r['hex'])),
            inputs=r['inputs'], ok=r['ok'], words=r['words'], fault=r.get('fault')) for r in rows]) + '\n')
        actual = json.loads(run(label + '-reference', [lake, 'env', 'lean', '--run',
            HERE / 'PositionReference.lean', program, entry, cases], cwd=ROOT / 'core'))
        sites = actual['fault_sites']
        faults.validate_fault_sites(dict(provider=provider.read_text()), sites, str(provider))
        observed = []
        for row in rows:
            answer = faults.reference_answer(dict(fault=row.get('fault'), **{
                k: row[k] for k in ('inputs', 'ok', 'words')}), str(provider), sites)
            observed.append(dict(id=row['id'], ok=row['ok'], words=row['words'],
                fault=answer['fault'], unchanged_memory=True, allocations=0))
        expected = dict(cases=len(rows), fault_sites=sites, observations=observed)
        assert actual == expected, (label, actual, expected)
        report['observations'].append(dict(subject=label, kind=kind, receiver='reference', observed=actual))
        report[kind + '_reference_observations'] += len(rows)

    def native(label, program, entry, rows, outputs, kind, grant=None):
        command = [CORE / 'nativeC', 'export', program, entry, 'vive_position']
        if grant is not None:
            rejected = run(label + '-missing-grant', command, 1)
            assert 'requires host trust for declaring module' in rejected
            command += ['--trust-foreign-module', grant]
        generated = program.parent / 'generated.c'
        generated.write_text(run(label + '-export', command))
        for mode, flags in MODES.items():
            binary = program.parent / (label + '-' + mode)
            run(label + '-' + mode + '-build', ['clang-18', '-std=c11', *flags,
                '-DOUTPUT_WORDS=' + str(outputs), '-I', ROOT / 'core/runtime',
                generated, HERE / 'position_observer.c', '-o', binary])
            for placement in ('left', 'right'):
                for row in rows:
                    actual = json.loads(run(label + '-' + mode + '-' + placement + '-' + row['id'],
                        [binary, row['hex'], *map(str, row['inputs']), placement]))
                    assert actual == dict(ok=row['ok'], words=row['words'], trace=row.get('trace', [])), (label, row, actual)
                    report['observations'].append(dict(subject=label, kind=kind, receiver='native',
                        mode=mode, placement=placement, case=row['id'], observed=actual))
                    report[kind + '_native_observations'] += 1
        save()

    def observer_controls():
        directory = out / 'observer-controls'
        directory.mkdir()
        fake = directory / 'fake.c'
        fake.write_text('''#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
extern bool vive_position_stamp(uint64_t, uint64_t *);
#if OUTPUT_WORDS == 2
#define SECOND , uint64_t *other
#else
#define SECOND
#endif
bool vive_position(const uint8_t *input,size_t length,uint64_t first,uint64_t last,
                   uint64_t mode,uint64_t *value SECOND) {
    if (first == 0) return false;
    *value = 123;
#if OUTPUT_WORDS == 2
    *other = 456;
#endif
    if (first == 3) {uint64_t out;vive_position_stamp(0,&out);vive_position_stamp(8,&out);}
    return first != 1;
}
''')
        for outputs in (1, 2):
            binary = directory / ('observer-' + str(outputs))
            prefix = 'observer-' + str(outputs)
            run(prefix + '-build', ['clang-18', '-std=c11', '-O0', '-DOUTPUT_WORDS=' + str(outputs),
                fake, HERE / 'position_observer.c', '-o', binary])
            for placement in ('left', 'right'):
                for mode in range(4):
                    text = run(prefix + '-' + placement + '-' + str(mode),
                        [binary, '1020', mode, 0, 0, placement], 4 if mode == 1 else 0)
                    if mode != 1:
                        assert json.loads(text) == dict(ok=mode != 0,
                            words=([123] if outputs == 1 else [123, 456]) if mode else [],
                            trace=[0, 8] if mode == 3 else [])
                    report['observer_checks'] += 1
                for index, invalid in enumerate(('-1', '18446744073709551616')):
                    run(prefix + '-' + placement + '-invalid-' + str(index),
                        [binary, '1020', invalid, 0, 0, placement], 2)
                    report['observer_checks'] += 1
        save()

    save()
    try:
        run('python-version', [sys.executable, '--version'])
        run('clang-version', ['clang-18', '--version'])
        run('lean-version', [lake, 'env', 'lean', '--version'], cwd=ROOT / 'core')
        observer_controls()
        for name in ('literal-positions.json', 'literal-ordering.json', 'position-faults.json'):
            corpus = json.loads((HERE / name).read_text())
            group = name.removesuffix('.json')
            directory = out / group
            directory.mkdir()
            ordering = name == 'literal-ordering.json'
            if name == 'literal-positions.json':
                provider = ROOT / corpus['provider']
                model = provider
                cases = corpus['cases']
            else:
                provider, model = directory / 'provider.vive', directory / 'model.vive'
                provider.write_text(corpus['native_provider'] if ordering else corpus['provider'])
                model.write_text(corpus['reference_provider'] if ordering else corpus['provider'])
                cases = corpus['cases'] if ordering else [dict(id='fault-holdout', **corpus)]
            for case in cases:
                if case[args.phase]['status'] != 'checked':
                    continue
                unchanged()
                place = directory / case['id']
                place.mkdir()
                source = place / 'source.vive'
                source.write_text(case['source'])
                for entry in dict.fromkeys(r.get('entry', 'run') for r in case['observations']):
                    rows = [r for r in case['observations'] if r.get('entry', 'run') == entry]
                    for strategy in ('inline', 'shared'):
                        label = group + '-' + case['id'] + '-' + entry + '-' + strategy
                        program = emit(label, place / (entry + '-' + strategy), source, provider, entry, strategy)
                        ref_program = (emit(label + '-model', place / (entry + '-' + strategy + '-model'),
                            source, model, entry, strategy) if ordering else program)
                        reference(label, ref_program, 'surface_export', rows, 'source',
                                  model if ordering else provider)
                        native(label, program, 'surface_export', rows, 1 if entry == 'ignore' else 2,
                               'source', provider if ordering else None)
        control = json.loads((HERE / 'position-controls.json').read_text())
        directory = out / 'manual'
        directory.mkdir()
        program = directory / 'program.vive'
        program.write_bytes((HERE / control['source']).read_bytes())
        admit('manual', program)
        report['artifacts'].append(dict(subject='manual', kind='manual', core=program.read_text()))
        for entry in dict.fromkeys(r['entry'] for r in control['cases']):
            rows = [dict(inputs=control['inputs'], **r) for r in control['cases'] if r['entry'] == entry]
            reference('manual-' + entry, program, entry, rows, 'manual', program)
            native('manual-' + entry, program, entry, rows, 1, 'manual')
        unchanged()
        report['status'] = 'passed'
    except BaseException:
        report['status'] = 'failed'
        raise
    finally:
        save()
    print(json.dumps({k: report[k] for k in ('status', 'phase', 'core_admissions',
        'source_reference_observations', 'source_native_observations',
        'manual_reference_observations', 'manual_native_observations')}))


if __name__ == '__main__':
    main()
