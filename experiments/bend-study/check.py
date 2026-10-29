#!/usr/bin/env python3
"""Inspect pinned Bend 2 through its checker API and actual C/JS outputs."""
import argparse
import json
import os
from pathlib import Path
import platform
import subprocess
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PIN = '9d514f3bb0d77524fcaa652645c902e4524eb838'
PROFILES = {
    'official-style-O3': ['-O3'],
    'size-Oz-gc': ['-Oz', '-ffunction-sections', '-fdata-sections', '-Wl,--gc-sections', '-s'],
}
LIMITS = ('Finite independently authored probes through Bend checker/compiler APIs on Node, '
          'not the Bun CLI proof gate, Lean --verdict, a kernel audit, GPU or parallel speed test. '
          'Single load/check/emission/build durations are diagnostics, not benchmark estimates. '
          'Binary sizes describe dynamically linked Linux artifacts, not complete deployment '
          'bytes or feature parity with Vive/C. An accepted unbalanced Array is expected to '
          'fail-stop natively; this is an upstream documented runtime limit, not a new soundness claim.')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--checkout', type=Path, required=True)
    parser.add_argument('--artifacts', type=Path, required=True)
    args = parser.parse_args()
    upstream, out = args.checkout.resolve(), args.artifacts.resolve()
    out.mkdir(parents=True, exist_ok=False)
    assert subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=upstream, text=True).strip() == PIN
    assert not subprocess.check_output(['git', 'status', '--porcelain'], cwd=upstream, text=True).strip()
    assert not subprocess.check_output(['git', 'status', '--porcelain', '--', str(HERE.relative_to(ROOT))],
                                       cwd=ROOT, text=True).strip()
    report = dict(status='running', upstream_repository='https://github.com/bendlang/bend',
        upstream_revision=PIN, vive_revision=subprocess.check_output(['git', 'rev-parse', 'HEAD'],
            cwd=ROOT, text=True).strip(), host=dict(system=platform.system(), machine=platform.machine()),
        commands=[], cases=[], profiles=PROFILES, proof_kernel_executed=False,
        official_bun_cli_executed=False, gpu_executed=False, limits=LIMITS)

    def norm(text):
        return text.replace(str(out), '$RUNS').replace(str(upstream), '$BEND_ROOT').replace(str(ROOT), '$VIVE_ROOT')

    def save():
        (out / 'report.json').write_text(json.dumps(report, indent=2) + '\n')

    def run(label, argv, expected=0):
        start = time.monotonic()
        try:
            p = subprocess.run([str(x) for x in argv], cwd=ROOT, text=True,
                capture_output=True, timeout=120, env={**os.environ, 'BEND_LIB': str(out / 'packages')})
        except subprocess.TimeoutExpired:
            report['commands'].append(dict(label=label, outcome='timeout', timeout_seconds=120))
            save()
            raise
        receipt = dict(label=label, argv=[norm(str(x)) for x in argv], exit_code=p.returncode,
                       stdout=norm(p.stdout), stderr=norm(p.stderr), diagnostic_seconds=time.monotonic()-start)
        report['commands'].append(receipt)
        save()
        assert p.returncode == expected, receipt
        return p.stdout, p.stderr

    try:
        run('node-version', ['node', '--version'])
        run('clang-version', ['clang-18', '--version'])
        run('size-version', ['size', '--version'])
        cases = json.loads((HERE / 'cases.json').read_text())['cases']
        for case in cases:
            name = case['id']
            directory = out / name
            directory.mkdir()
            source, prefix = directory / 'main.bend', directory / 'program'
            source.write_text(case['source'])
            raw, err = run(name + '-check-emit', ['node', HERE / 'probe.mjs', upstream, source, prefix],
                           expected=0 if case['checker'] == 'accept' else 2)
            assert not err
            actual = json.loads(raw)
            row = dict(id=name, checker=actual['status'], api_observation=actual, binaries={})
            report['cases'].append(row)
            if case['checker'] == 'reject':
                assert actual['status'] == 'rejected-or-failed' and actual['error']
                assert 'check_ms' not in actual['times'], 'failed after checking rather than refused'
                continue
            assert actual['status'] == 'checked-and-emitted' and actual['interpreter'] == case['interpreter']
            # JS is a second actual runtime. Its documented flat Array limit
            # is tested separately from the mathematical interpreter value.
            js_out, js_err = run(name + '-js', ['node', prefix.with_suffix('.js')],
                                 expected=case['native_exit'])
            if case['native_exit'] == 0:
                assert js_out == case['native_stdout'] and not js_err
            else:
                assert 'runtime fail-stop' in js_err
            for profile, flags in PROFILES.items():
                binary = directory / profile
                run(name + '-' + profile + '-build', ['clang-18', '-std=c11', *flags,
                    prefix.with_suffix('.c'), '-lpthread', '-lm', '-o', binary])
                result, error = run(name + '-' + profile + '-run',
                    [binary, '+RTS', '--threads', '1', '--gpu', 'off'], expected=case['native_exit'])
                assert result == case['native_stdout'] and error == case['native_stderr']
                sections, _ = run(name + '-' + profile + '-sections', ['size', binary])
                dynamic, _ = run(name + '-' + profile + '-needed', ['readelf', '-d', binary])
                row['binaries'][profile] = dict(bytes=binary.stat().st_size,
                    sections_receipt=name + '-' + profile + '-sections',
                    dynamic_receipt=name + '-' + profile + '-needed')
        # Direct byte comparisons are observations, not a presumed optimizer win.
        base = out / 'scalar/program.c'
        report['same_generated_c_as_scalar'] = {name: (out / name / 'program.c').read_bytes() == base.read_bytes()
            for name in ('unreachable_proof', 'erased_proof', 'affine_discard')}
        for profile in PROFILES:
            c = out / 'output-control.c'
            c.write_text('#include <stdio.h>\nint main(void) { puts("42"); return 0; }\n')
            binary = out / ('output-control-' + profile)
            run(profile + '-c-control-build', ['clang-18', '-std=c11', *PROFILES[profile], c, '-o', binary])
            result, error = run(profile + '-c-control-run', [binary])
            assert result == '42\n' and not error
            report.setdefault('output_only_c_control_bytes', {})[profile] = binary.stat().st_size
        report.update(status='passed', checked_cases=8, checker_refusals=3,
                      native_runs=10, js_runs=5, unbalanced_runtime_limits_observed=True)
        save()
        print('PASS: eight source probes; three checker refusals; ten native and five JS runs')
    except BaseException:
        report['status'] = 'failed'
        save()
        raise


if __name__ == '__main__':
    main()
