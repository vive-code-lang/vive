"""Admit frozen wrong translations and observe values and native effect order."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
sys.path.insert(0, str(ROOT))
from surface.tests.cross_layer.processes import run_process
from importlib import import_module
mutations = import_module('surface.tests.libraries.borrowed-bytes.syntax.position_mutations')
MODES = {'O0': ['-O0'], 'O2': ['-O2'], 'sanitized': [
    '-O1', '-g', '-fsanitize=address,undefined', '-fno-sanitize-recover=all', '-fno-omit-frame-pointer']}
CORE = ROOT / 'core/.lake/build/bin'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lake', type=Path, required=True)
    parser.add_argument('--core-tools-built-from', required=True)
    parser.add_argument('--freeze', required=True)
    parser.add_argument('--mutation-freeze', required=True)
    parser.add_argument('--artifacts', type=Path, required=True)
    args = parser.parse_args()
    lake, out = args.lake.resolve(), args.artifacts.resolve()
    out.mkdir(parents=True, exist_ok=False)

    def git(*argv):
        return subprocess.check_output(['git', *argv], cwd=ROOT, text=True).strip()

    revision, build = git('rev-parse', 'HEAD'), git('rev-parse', args.core_tools_built_from)

    def unchanged():
        assert git('rev-parse', 'HEAD') == revision
        assert not git('status', '--porcelain', '--', 'core', 'surface/compiler', 'surface/tools', str(HERE.relative_to(ROOT)))

    unchanged()
    assert not git('diff', build, revision, '--', 'core')
    for ref, names in ((args.freeze, ('literal-positions.json', 'literal-ordering.json')),
                       (args.mutation_freeze, ('position-mutants.json',))):
        frozen = git('rev-parse', ref)
        for name in names:
            assert subprocess.check_output(['git', 'show', frozen + ':' + str((HERE / name).relative_to(ROOT))], cwd=ROOT) == (HERE / name).read_bytes()
    contract = json.loads((HERE / 'position-mutants.json').read_text())
    report = dict(status='running', route='position-admitted-mutants-v1', source_revision=revision,
        core_tools_built_from=build, contract_freeze=git('rev-parse', args.freeze),
        mutation_freeze=git('rev-parse', args.mutation_freeze), commands=[], subjects=[],
        core_admissions=0, reference_observations=0, native_observations=0,
        reference_detections=0, native_detections=0,
        limits='Deliberately wrong admitted Core;original maps locate mutations but do not describe changed Core. '
               'Pure Reference cannot observe two native-only ordering mutations. No performance/native-proof claim.')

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
            report['commands'].append(dict(label=label, argv=list(map(norm, argv)), outcome='timeout',
                stdout=norm(error.stdout or ''), stderr=norm(error.stderr or '')))
            save()
            raise
        report['commands'].append(dict(label=label, argv=list(map(norm, argv)), cwd=norm(cwd),
            exit_code=result.returncode, stdout=norm(result.stdout), stderr=norm(result.stderr)))
        save()
        assert result.returncode == code, (label, result.stdout, result.stderr)
        assert not result.stderr if code == 0 else not result.stdout
        return result.stdout if code == 0 else result.stderr

    def emit(label, directory, source, provider):
        directory.mkdir()
        program, mapping = directory / 'original.vive', directory / 'original.map.json'
        assert run(label + '-emit', [ROOT / 'surface/vive', 'emit-core-export', source,
            '--entry', 'run', '--calls', 'shared', '--output', program, '--map', mapping,
            '--core-library', provider, '--core-query', 'compiled', '--lake', lake]) == ''
        run(label + '-admit', [CORE / 'vive', 'check', program])
        report['core_admissions'] += 1
        changed = directory / 'changed.vive'
        return program, changed, json.loads(mapping.read_text())

    def reference(label, program, row, expected):
        case = dict(id=row['id'], bytes=list(bytes.fromhex(row['hex'])), inputs=row['inputs'],
                    ok=expected['ok'], words=expected['words'], fault=None)
        tape = program.parent / (label + '-cases.json')
        tape.write_text(json.dumps([case]) + '\n')
        actual = json.loads(run(label + '-reference', [lake, 'env', 'lean', '--run',
            HERE / 'PositionReference.lean', program, 'surface_export', tape], cwd=ROOT / 'core'))
        assert actual == dict(cases=1, fault_sites=[], observations=[dict(id=row['id'],
            ok=expected['ok'], words=expected['words'], fault=None, unchanged_memory=True, allocations=0)])
        report['reference_observations'] += 1
        return dict(input=case, observed=actual)

    def native(label, program, row, expected, grant):
        command = [CORE / 'nativeC', 'export', program, 'surface_export', 'vive_position']
        if grant is not None: command += ['--trust-foreign-module', grant]
        c = program.parent / (label + '.c')
        c.write_text(run(label + '-export', command))
        observations = []
        for mode, flags in MODES.items():
            binary = program.parent / (label + '-' + mode)
            run(label + '-' + mode + '-build', ['clang-18', '-std=c11', *flags,
                '-DOUTPUT_WORDS=2', '-I', ROOT / 'core/runtime', c, HERE / 'position_observer.c', '-o', binary])
            for placement in ('left', 'right'):
                actual = json.loads(run(label + '-' + mode + '-' + placement,
                    [binary, row['hex'], *map(str, row['inputs']), placement]))
                assert actual == expected, (label, actual, expected)
                observations.append(dict(mode=mode, placement=placement, observed=actual))
                report['native_observations'] += 1
        return observations

    save()
    try:
        run('clang-version', ['clang-18', '--version'])
        run('lean-version', [lake, 'env', 'lean', '--version'], cwd=ROOT / 'core')
        for mutation in contract['mutants']:
            unchanged()
            directory = out / mutation['id']
            directory.mkdir()
            ordering = mutation['corpus'] == 'literal-ordering.json'
            if mutation['corpus'] == 'position-mutants.json':
                source_case = contract['holdout']
                provider = ROOT / 'surface/tests/libraries/borrowed-bytes/window-outcomes/provider.vive'
                model = provider
            else:
                corpus = json.loads((HERE / mutation['corpus']).read_text())
                source_case = next(c for c in corpus['cases'] if c['id'] == mutation['program'])
                if ordering:
                    provider, model = directory / 'provider.vive', directory / 'model.vive'
                    provider.write_text(corpus['native_provider'])
                    model.write_text(corpus['reference_provider'])
                else:
                    provider = ROOT / corpus['provider']
                    model = provider
            source = directory / 'source.vive'
            source.write_text(source_case['source'])
            row = next(r for r in source_case['observations'] if r['id'] == mutation['case'])
            label = mutation['id']
            program, changed, mapping = emit(label, directory / 'native', source, provider)
            changed.write_text(mutations.mutate(program.read_text(), mapping, source_case['source'], label))
            run(label + '-changed-admit', [CORE / 'vive', 'check', changed])
            report['core_admissions'] += 1
            if ordering:
                ref_program, ref_changed, ref_map = emit(label + '-model', directory / 'model', source, model)
                ref_changed.write_text(mutations.mutate(ref_program.read_text(), ref_map, source_case['source'], label))
                run(label + '-model-changed-admit', [CORE / 'vive', 'check', ref_changed])
                report['core_admissions'] += 1
            else:
                ref_program, ref_changed = program, changed
            original = dict(ok=row['ok'], words=row['words'], trace=row.get('trace', []))
            predicted = mutation['mutant']
            original_ref = reference(label + '-original', ref_program, row, original)
            changed_ref = reference(label + '-changed', ref_changed, row, predicted)
            ref_detected = ((predicted['ok'], predicted['words']) != (row['ok'], row['words']))
            assert ref_detected is mutation['reference_detected']
            native_detected = predicted != original
            assert native_detected is mutation['native_detected']
            original_native = native(label + '-original', program, row, original, provider if ordering else None)
            changed_native = native(label + '-changed', changed, row, predicted, provider if ordering else None)
            report['reference_detections'] += int(ref_detected)
            report['native_detections'] += int(native_detected)
            report['subjects'].append(dict(id=label, mutation=mutation, original_case=row,
                source=source_case['source'], native_provider=provider.read_text(), model_provider=model.read_text(),
                original_core=program.read_text(), changed_core=changed.read_text(), original_mapping=mapping,
                original_model=ref_program.read_text(), changed_model=ref_changed.read_text(),
                original_reference=original_ref, changed_reference=changed_ref,
                original_native=original_native, changed_native=changed_native,
                reference_detected=ref_detected, native_detected=native_detected))
            save()
        unchanged()
        report['status'] = 'passed'
    except BaseException:
        report['status'] = 'failed'
        raise
    finally:
        save()
    print(json.dumps({k: report[k] for k in ('status', 'core_admissions', 'reference_observations',
        'native_observations', 'reference_detections', 'native_detections')}))


if __name__ == '__main__':
    main()
