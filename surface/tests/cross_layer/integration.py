#!/usr/bin/env python3
"""Required full-flow scalar gate. Missing tools and skipped stages cannot pass."""
import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from contextlib import nullcontext
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[3]
sys.path[:0] = [str(ROOT), str(ROOT / 'surface/tests')]
from compiler_sources import compiler_sources
from surface.tools.json_wire import encode
from oracles import corpus, expected, input_refusal, KNOWN

CORE = ROOT / 'core'
CLI = ROOT / 'surface/vive'


def run(argv, *, cwd=ROOT, timeout=60):
    proc = subprocess.run([str(x) for x in argv], cwd=cwd, capture_output=True,
                          text=True, timeout=timeout)
    if proc.returncode:
        raise AssertionError(f'pipeline tool failed ({proc.returncode}): {argv[0]}\n{proc.stderr[-2500:]}')
    return proc.stdout


def result(text, is_bool=False):
    # Intentionally independent of the Surface CLI's result normalization.
    value = json.loads(text)
    assert value.get('status') in ('ok', 'err'), value
    live = [row['word'] for row in value['rows'] if row['word'] is not None]
    if value['status'] == 'err':
        assert not live, value
        return {'status': 'err'}
    assert len(live) == 1 and type(live[0]) is int, value
    if is_bool:
        assert live[0] in (0, 1), value
        return {'status': 'ok', 'value': live[0] == 1}
    return {'status': 'ok', 'value': live[0]}


def execute_core(path, directory, cc, bins, *, is_bool=False, native=True):
    times = {}; started = time.monotonic()
    run([bins['vive'], 'check-exe', path], cwd=CORE)
    times['core_admission'] = time.monotonic() - started; started = time.monotonic()
    observed = result(run([bins['vive'], 'run', path, '--observe'], cwd=CORE), is_bool)
    times['core_reference'] = time.monotonic() - started
    outputs = {'reference': observed}
    sizes = {}
    if native:
        c = directory / 'program.c'
        started = time.monotonic()
        c.write_text(run([bins['nativeC'], '--observe', path], cwd=CORE))
        times['core_c_emission'] = time.monotonic() - started
        for opt in ('0', '2'):
            exe = directory / ('program-O' + opt)
            started = time.monotonic()
            run([cc, '-std=c11', '-O'+opt, '-DVIVE_OBSERVE=1', '-pthread',
                 '-I', CORE / 'runtime', c, CORE / 'runtime/runtime.c', '-o', exe])
            times['native_compile_O'+opt] = time.monotonic() - started; started = time.monotonic()
            outputs['native-O'+opt] = result(run([exe]), is_bool)
            times['native_run_O'+opt] = time.monotonic() - started
            sizes['native-O'+opt] = exe.stat().st_size
    (directory / 'outcomes.json').write_text(json.dumps(outputs, indent=2) + '\n')
    return outputs, sizes, {name: round(value, 6) for name, value in times.items()}


def case_run(case, root, cc, bins):
    started = time.monotonic()
    directory = root / case['id']; directory.mkdir()
    source = ROOT / ('surface/spec/examples/sum.vive' if case['entry'] == 'sum_to'
                     else 'surface/tests/programs/scalars.vive')
    core, mapping = directory / 'generated.vive', directory / 'source-map.json'
    argv = [sys.executable, CLI, 'emit-core', source, '--entry', case['entry'],
            '--inputs', json.dumps(encode(case['inputs'])), '--output', core, '--map', mapping]
    refusal = input_refusal(case['entry'], case['inputs'])
    if refusal:
        rejected = subprocess.run(argv, cwd=ROOT, text=True, capture_output=True, timeout=60)
        assert case['expected']['status'] == 'trap' and rejected.returncode == 2
        diagnostic = json.loads(rejected.stderr)['diagnostic']
        assert diagnostic['code'] == 'S_INPUT' and refusal in diagnostic['message'], rejected
        assert not core.exists() and not mapping.exists()
        return {**case, 'source': source.relative_to(ROOT).as_posix(), 'input_refusal': diagnostic,
                'status': 'passed'}
    run(argv)
    emission_time = time.monotonic() - started
    records = json.loads(mapping.read_text())
    assert records['mappings'] and all(r['line'] > 0 and r['column'] > 0 for r in records['mappings'])
    is_bool = case['entry'] in ('short_and', 'short_or', 'boolean', 'inferred_bool')
    outputs, sizes, times = execute_core(core, directory, cc, bins, is_bool=is_bool)
    times['surface_emit_process'] = round(emission_time, 6)
    for stage, value in outputs.items():
        wanted = {'status': 'err'} if case['expected']['status'] == 'trap' else case['expected']
        assert value == wanted, (case['id'], stage, value, case['expected'])
    return {**case, 'source': source.relative_to(ROOT).as_posix(),
            'generated_core': f"{case['id']}/generated.vive",
            'source_map': f"{case['id']}/source-map.json",
            'outcomes': outputs, 'artifact_bytes': sizes,
            'stage_seconds': times,
            'elapsed_seconds': round(time.monotonic()-started, 4), 'status': 'passed'}


def controls(root, cc, bins):
    control_root = root / 'controls'; control_root.mkdir()
    def stage(name):
        directory = control_root / name; directory.mkdir()
        return directory, directory / 'source.vive', directory / 'generated.vive'
    original = ROOT / 'surface/spec/examples/sum.vive'
    def emit(path, inputs, core):
        run([sys.executable, CLI, 'emit-core', path, '--entry', 'sum_to',
             '--inputs', json.dumps(encode(inputs)), '--output', core])
        return core.read_text()
    directory, source, core = stage('baseline')
    base = emit(original, [4], core)
    directory, source, core = stage('source-edit')
    source.write_text(original.read_text().replace('return total', 'return Total(n)'))
    edited = emit(source, [4], core); assert edited != base
    outputs, _, _ = execute_core(core, directory, cc, bins)
    assert all(x == {'status': 'ok', 'value': 4} for x in outputs.values()), outputs
    directory, source, core = stage('cosmetic-edit')
    source.write_text('// Cosmetic edit\n' + original.read_text())
    emit(source, [4], core); outputs, _, _ = execute_core(core, directory, cc, bins)
    assert all(x == {'status': 'ok', 'value': 10} for x in outputs.values()), outputs
    mutations = []
    directory, source, core = stage('comparison-mutation')
    original_core = emit(original, [4], core)
    (directory / 'original.vive').write_text(original_core)
    mutated, count = re.subn(r'(?m)^([ \t]*)int\.lt(?= )', r'\1int.le', original_core)
    assert count == 1, 'expected one strict loop comparison'
    core.write_text(mutated); outputs, _, _ = execute_core(core, directory, cc, bins)
    assert all(x != expected('sum_to', [4]) for x in outputs.values())
    mutations.append('comparison < changed to <= detected in reference and both native profiles')
    # Remove the actual input guard; no compiler implementation helpers are used.
    # The loop still traps at its Count boundary, so use a simple identity program
    # to isolate a missing input guard rather than credit a surviving guard.
    directory, source, core = stage('domain-guard-mutation')
    source.write_text('pub domain N = 0..=20\npub fn narrow(n:word):N => N(n)?\n')
    run([sys.executable, CLI, 'emit-core', source, '--entry', 'narrow', '--inputs', '[21]', '--output', core])
    emitted = core.read_text()
    (directory / 'original.vive').write_text(emitted)
    outputs, _, _ = execute_core(core, directory, cc, bins)
    assert all(x == {'status': 'err'} for x in outputs.values())
    widened = emitted.replace('0 ..= 20', '0 ..= 21')
    assert widened != emitted
    core.write_text(widened)
    outputs, _, _ = execute_core(core, directory, cc, bins)
    assert all(x == {'status': 'ok', 'value': 21} for x in outputs.values())
    mutations.append('widened conversion bound detected in reference and both native profiles')

    # Public CLI routes are tested as well as the inspectable stage-by-stage path.
    prefix = [sys.executable, str(CLI)]
    directory, source, core = stage('cli-run')
    observed = run(prefix + ['run', original, '--entry', 'sum_to', '--inputs', '[4]'])
    (directory / 'observation.json').write_text(observed)
    assert json.loads(observed) == {'status': 'ok', 'result': 10}
    directory, source, core = stage('cli-input-refusal')
    refused = subprocess.run(prefix + ['run', str(original), '--entry', 'sum_to', '--inputs', '[21]'],
                             capture_output=True, text=True, timeout=60, cwd=ROOT)
    (directory / 'stdout.json').write_text(refused.stdout)
    (directory / 'stderr.txt').write_text(refused.stderr)
    assert refused.returncode == 2 and json.loads(refused.stderr)['diagnostic']['code'] == 'S_INPUT'
    directory, source, core = stage('cli-rejection')
    source.write_text('pub domain N = 0..=1\npub fn f(n:N):N => 2\n')
    rejected = subprocess.run(prefix + ['check', str(source)], capture_output=True, text=True, timeout=60, cwd=ROOT)
    (directory / 'stdout.txt').write_text(rejected.stdout)
    (directory / 'diagnostic.json').write_text(rejected.stderr)
    assert rejected.returncode == 2 and json.loads(rejected.stderr)['diagnostic']['code'] == 'S_CORE_REJECTED'
    directory, source, core = stage('cli-build')
    executable = directory / 'cli-program'
    built = run(prefix + ['build', original, '--entry', 'sum_to', '--inputs', '[4]', '--output', executable])
    (directory / 'build.json').write_text(built)
    observed = run([executable]); (directory / 'observation.json').write_text(observed)
    assert json.loads(built)['status'] == 'built' and result(observed) == expected('sum_to', [4])
    return {'source_edit_changes_behavior': True, 'cosmetic_edit_preserves_behavior': True,
            'public_cli_run_build_rejection': 'passed',
            'mutation_controls': mutations}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lake', default=shutil.which('lake'))
    parser.add_argument('--jobs', type=int, default=4, choices=range(1, 9))
    parser.add_argument('--report', type=Path, required=True)
    parser.add_argument('--artifacts', type=lambda value: Path(value).resolve(),
                        help='retain generated witnesses in a new directory')
    args = parser.parse_args()
    started = time.monotonic()
    report = {'schema_version': 1, 'profile': 'typed scalars', 'status': 'running', 'passed': False,
              'stage': 'toolchain', 'cases': []}
    args.report.parent.mkdir(parents=True, exist_ok=True)
    def save():
        temporary = args.report.with_suffix(args.report.suffix + '.tmp')
        temporary.write_text(json.dumps(report, indent=2) + '\n'); temporary.replace(args.report)
    save()
    try:
        # Resolve the system C compiler before placing Lean's tools on PATH.
        # The standalone Lean distribution may include a non-system clang.
        cc = os.environ.get('CC') or shutil.which('cc') or shutil.which('clang')
        if not cc:
            raise RuntimeError('native C compiler missing; integration cannot be skipped')
        cc = shutil.which(cc) or cc
        os.environ['CC'] = cc
        if not args.lake:
            raise RuntimeError('pinned Core lake is required; integration cannot be skipped')
        lake = Path(args.lake).resolve()
        os.environ['PATH'] = str(lake.parent) + os.pathsep + os.environ.get('PATH', '')
        version = run([lake, 'env', 'lean', '--version'], cwd=CORE).strip()
        expected_version = (CORE / 'lean-toolchain').read_text().strip().split(':v')[-1]
        assert 'version ' + expected_version + ',' in version, version
        build_start = time.monotonic()
        run([lake, 'build', 'vive', 'nativeC'], cwd=CORE, timeout=1200)
        report['core_tool_build_seconds'] = round(time.monotonic() - build_start, 6)
        bins = {name: CORE / '.lake/build/bin' / name for name in ('vive', 'nativeC')}
        for entry, inputs, answer in KNOWN:
            assert expected(entry, inputs) == answer
        cases = corpus()
        report.update(stage='full-flow', base_commit=run(['git', 'rev-parse', 'HEAD']).strip(),
            seed=7823, expected_cases=len(cases),
            toolchains={'lean': version, 'python': sys.version.split()[0],
                        'c': run([cc, '--version']).splitlines()[0]},
            source_paths=compiler_sources(ROOT) + [p.relative_to(ROOT).as_posix() for p in [
                ROOT / 'surface/tests/oracles.py', Path(__file__),
                CLI,
                ROOT / 'surface/spec/examples/sum.vive',
                ROOT / 'surface/tests/programs/scalars.vive',
                ROOT / 'docs/spec/sources.lock.json']],
            native_flags=['-std=c11', '-DVIVE_OBSERVE=1', '-pthread'],
            native_profiles=['-O0', '-O2'], witnesses_retained=bool(args.artifacts))
        save()
        if args.artifacts:
            args.artifacts.mkdir(parents=True)
        artifacts = nullcontext(args.artifacts) if args.artifacts else tempfile.TemporaryDirectory(prefix='vive-surface-tests-')
        with artifacts as temporary:
            directory = Path(temporary)
            with ThreadPoolExecutor(max_workers=args.jobs) as pool:
                futures = {pool.submit(case_run, case, directory, cc, bins): case for case in cases}
                for future in as_completed(futures):
                    try:
                        report['cases'].append(future.result())
                    except Exception:
                        report['failed_case'] = futures[future]
                        for pending in futures:
                            pending.cancel()
                        raise
                    if len(report['cases']) % 20 == 0:
                        print(f"Full-flow cases: {len(report['cases'])}/{len(cases)}", flush=True); save()
            report['controls'] = controls(directory, cc, bins)
        report['cases'].sort(key=lambda x: x['id'])
        refused = sum('input_refusal' in row for row in report['cases'])
        report.update(status='passed', passed=True, stage='complete', input_refusals=refused,
            elapsed_seconds=round(time.monotonic()-started, 3),
            limitations=['Scalar development subset only; no resource/concurrency/host-export/Wasm/Defra parity.',
                        'Inputs are bound in a generated standalone Core entry; no dynamic native ABI.',
                        'Observed native test artifacts include tracing support; sizes are not deployment wins.',
                        'Independent finite tests and mutation controls are not a compiler correctness proof.'])
        save()
        print(f'PASS: {refused} input refusals and {len(cases)-refused} cases through Core admission/reference and native -O0/-O2, plus edit/mutation controls.')
        return 0
    except Exception as error:
        report.update(status='failed', passed=False, error=str(error),
                      elapsed_seconds=round(time.monotonic()-started, 3))
        save(); print(f'FAIL: {error}', file=sys.stderr); return 1


if __name__ == '__main__':
    raise SystemExit(main())
