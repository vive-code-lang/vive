#!/usr/bin/env python3
"""Compare real callable emission strategies on fixed repeated-helper programs."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[2]
LIMIT = 1_000_000
SENTINEL = 0xDEADBEEFF00DFADE
DRIVER = r'''#include <stdbool.h>
#include <stdint.h>
#include <inttypes.h>
#include <stdlib.h>
#include <stdio.h>
extern bool vive_sharing(uint64_t, uint64_t *);
int main(int argc, char **argv) {
    if (argc != 2) return 2;
    uint64_t out = UINT64_C(16045690985124854494);
    bool ok = vive_sharing(strtoull(argv[1], NULL, 10), &out);
    if (!ok && out != UINT64_C(16045690985124854494)) return 3;
    if (ok) printf("{\"status\":\"ok\",\"value\":%" PRIu64 "}\n", out);
    else puts("{\"status\":\"trap\"}");
    return 0;
}
'''


def source(count):
    header = '''module sharing;
domain Count = 0..4;
domain Value = 0..1000000;
mix(n) -> Value {
    i: Count := 0;
    value := n;
    while i < 4 { value = value * 3 + 1; i = i + 1; }
    return value;
}
pub solve(n: Value) -> Value {
    total := 0;
'''
    return header + ''.join(f'    total = total + mix(n + {i});\n' for i in range(count)) + '    return total;\n}\n'


def expected(count, n):
    # Exact arithmetic series, independent of source parsing and loop lowering.
    result = count * 81 * n + 81 * count * (count - 1) // 2 + 40 * count
    return {'status': 'ok', 'value': result} if 0 <= n <= LIMIT and result <= LIMIT else {'status': 'trap'}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifacts', type=Path, required=True)
    parser.add_argument('--report', type=Path, required=True)
    parser.add_argument('--cc', default=os.environ.get('CC', shutil.which('cc')))
    args = parser.parse_args()
    report = {'status': 'running', 'passed': False, 'counts': [], 'call_counts': [1, 2, 4, 8]}
    args.report.parent.mkdir(parents=True, exist_ok=True)

    def save():
        temp = args.report.with_suffix('.json.tmp'); temp.write_text(json.dumps(report, indent=2)+'\n')
        temp.replace(args.report)

    def run(label, argv):
        started = time.monotonic()
        result = subprocess.run([str(x) for x in argv], cwd=ROOT, capture_output=True, text=True, timeout=120)
        (logs / (label+'.stdout')).write_text(result.stdout)
        (logs / (label+'.stderr')).write_text(result.stderr)
        if result.returncode:
            raise RuntimeError(f'{label}: {result.returncode}: {result.stderr[-2000:]}')
        return result.stdout, round(time.monotonic()-started, 6)

    save()
    try:
        out = args.artifacts.resolve(); out.mkdir(parents=True, exist_ok=False)
        logs = out / 'logs'; logs.mkdir()
        cc = shutil.which(args.cc) if args.cc else None
        size = shutil.which('size')
        if not cc or not size:
            raise RuntimeError('C compiler and size tool required; no skipped stage may pass')
        native = ROOT / 'core/.lake/build/bin/nativeC'
        report.update(git_base=run('git', ['git', 'rev-parse', 'HEAD'])[0].strip(),
            compiler=run('cc-version', [cc, '--version'])[0].splitlines()[0],
            size_tool=run('size-version', [size, '--version'])[0].splitlines()[0],
            sources=['surface/compiler/frontend.py', 'surface/compiler/shared.py', 'surface/compiler/cli.py',
                     'surface/tests/call_sharing.py'],
            compile_flags=['-std=c11', '-ffunction-sections', '-fdata-sections'],
            link_flags=['-Wl,--gc-sections', '-Wl,--build-id=none', '-s'])
        assert expected(1, 0) == {'status': 'ok', 'value': 40}
        assert expected(2, 0) == {'status': 'ok', 'value': 161}
        assert expected(4, 0) == {'status': 'ok', 'value': 646}
        assert expected(8, 0) == {'status': 'ok', 'value': 2588}
        for count in report['call_counts']:
            directory = out / str(count); directory.mkdir()
            fixture = directory / 'source.vive'; fixture.write_text(source(count))
            driver = directory / 'driver.c'; driver.write_text(DRIVER)
            constant = 81 * count * (count - 1) // 2 + 40 * count
            last = (LIMIT - constant) // (81 * count)
            values = sorted({0, 1, 2, 7, 100, last-1, last, last+1, 12345, LIMIT, LIMIT+1, 2**64-1})
            observations = {str(value): {'expected': expected(count, value), 'outcomes': {}} for value in values}
            strategies = {}
            for strategy in ('inline', 'shared'):
                label = str(count)+'-'+strategy
                program = directory / (strategy+'.vive'); c = directory / (strategy+'.c')
                _, emit_time = run(label+'-emit', [sys.executable, ROOT/'surface/vive', 'emit-core-export', fixture,
                    '--entry', 'solve', '--calls', strategy, '--output', program, '--map', directory/(strategy+'.map.json')])
                code, render_time = run(label+'-export', [native, 'export', program, 'surface_export', 'vive_sharing'])
                c.write_text(code)
                stats = {'core_bytes': program.stat().st_size, 'c_bytes': c.stat().st_size,
                    'surface_emission_seconds': emit_time, 'core_c_emission_seconds': render_time, 'native': {}}
                for value in values:
                    raw = json.loads(run(label+'-reference-'+str(value), [native, 'reference', program, 'surface_export', value])[0])
                    assert raw['status'] in ('ok', 'err')
                    assert raw['status'] != 'err' or raw['result'] is None
                    result = {'status': 'ok', 'value': raw['result']} if raw['status']=='ok' else {'status':'trap'}
                    assert result == observations[str(value)]['expected'], (count, strategy, value, result)
                    observations[str(value)]['outcomes'][strategy+'-reference'] = result
                for opt in ('2', 's'):
                    tag = label+'-O'+opt
                    obj, binary = directory/(strategy+'-O'+opt+'.o'), directory/(strategy+'-O'+opt)
                    _, compile_time = run(tag+'-compile', [cc, '-std=c11', '-O'+opt, '-ffunction-sections',
                        '-fdata-sections', '-I', ROOT/'core/runtime', '-c', c, '-o', obj])
                    run(tag+'-link', [cc, '-std=c11', '-O'+opt, '-Wl,--gc-sections', '-Wl,--build-id=none',
                                     '-s', obj, driver, '-o', binary])
                    sections = run(tag+'-sections', [size, '-A', '-d', obj])[0]
                    text_bytes = sum(int(row.split()[1]) for row in sections.splitlines() if row.startswith('.text'))
                    stats['native']['O'+opt] = {'object_bytes': obj.stat().st_size,
                        'text_bytes': text_bytes, 'driver_executable_bytes': binary.stat().st_size,
                        'compile_seconds': compile_time}
                    for value in values:
                        result = json.loads(run(tag+'-'+str(value), [binary, value])[0])
                        assert result == observations[str(value)]['expected'], (count, strategy, opt, value, result)
                        observations[str(value)]['outcomes'][strategy+'-O'+opt] = result
                strategies[strategy] = stats
            report['counts'].append({'repeated_calls': count, 'strategies': strategies, 'cases': observations})
            save(); print(f'{count} repeated calls: both strategies passed {len(values)} inputs', flush=True)
        # Exploratory capacity control added after the initial 1/2/4/8 probe.
        # Unsupported inline emission is not counted as a binary-size win.
        directory = out / 'capacity-32'; directory.mkdir()
        fixture = directory / 'source.vive'; fixture.write_text(source(32))
        driver = directory / 'driver.c'; driver.write_text(DRIVER)
        program, c = directory / 'shared.vive', directory / 'shared.c'
        refusal = subprocess.run([sys.executable, str(ROOT/'surface/vive'), 'emit-core-export',
            str(fixture), '--entry', 'solve'], cwd=ROOT, capture_output=True, text=True, timeout=120)
        assert refusal.returncode == 2 and json.loads(refusal.stderr)['diagnostic']['code'] == 'S_LIMIT'
        run('capacity-emit', [sys.executable, ROOT/'surface/vive', 'emit-core-export', fixture,
            '--entry', 'solve', '--calls', 'shared', '--output', program])
        c.write_text(run('capacity-export', [native, 'export', program, 'surface_export', 'vive_sharing'])[0])
        results = []
        last = (LIMIT - (81*32*31//2 + 40*32)) // (81*32)
        values = (0, 1, last, last+1, LIMIT, LIMIT+1, 2**64-1)
        binaries = {}
        for opt in ('2', 's'):
            binary = directory / ('shared-O'+opt)
            run('capacity-build-'+opt, [cc, '-std=c11', '-O'+opt, '-I', ROOT/'core/runtime', c, driver, '-o', binary])
            binaries[opt] = binary
        for value in values:
            wanted = expected(32, value)
            raw = json.loads(run('capacity-reference-'+str(value), [native, 'reference', program, 'surface_export', value])[0])
            assert raw == ({'status':'ok','result':wanted['value']} if wanted['status']=='ok' else {'status':'err','result':None})
            outcomes = {'reference': raw}
            for opt, binary in binaries.items():
                actual = json.loads(run('capacity-native-'+opt+'-'+str(value), [binary, value])[0])
                assert actual == wanted
                outcomes['native-O'+opt] = actual
            results.append({'input': value, 'expected': wanted, 'outcomes': outcomes})
        report['capacity_control'] = {'repeated_calls':32, 'selected_after_initial_probe':True,
            'inline_result':'S_LIMIT: generated slot budget exceeded', 'shared_result':'passed',
            'cases':results, 'scope':'Higher accepted call composition under bounded per-procedure slots; no size comparison to a missing inline binary'}
        report.update(status='passed', passed=True,
            limitations=['Fixed scalar call-sharing experiment, not resource/host/application evidence.',
                'Driver executables use the platform C library/loader; this is not a complete deployment comparison.',
                'Object text/bytes and emitted source sizes are distinct from complete executable size.',
                'Single process timings include launch overhead and are not a performance or compiler-latency benchmark.',
                'Git base does not attest uncommitted source; publish with the owning implementation checkpoint.'])
        save(); return 0
    except Exception as error:
        report.update(status='failed', passed=False, error=str(error)); save()
        print(f'FAIL: {error}', file=sys.stderr); return 1


if __name__ == '__main__':
    raise SystemExit(main())
