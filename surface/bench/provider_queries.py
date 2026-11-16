#!/usr/bin/env python3
"""Matched public-command latency; warm dependencies, no engine/default change."""
import argparse
import json
import os
from pathlib import Path
import random
import resource
import signal
import statistics
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parents[2]
FIXTURES = {
    'words': dict(source='surface/tests/libraries/writeback/program.vive', entry='nested',
                  provider='surface/tests/libraries/consumed-words/both.vive'),
    'owners': dict(source='surface/tests/temporary-words/slot-budget/peer/two-owner/discarded.vive',
                   entry='run', provider='surface/tests/temporary-words/slot-budget/peer/provider.vive'),
}


def measured_process(command):
    """Capture exact child usage with wait4; no cumulative RSS or extra wrapper."""
    command = list(map(str, command))
    with tempfile.TemporaryFile() as output, tempfile.TemporaryFile() as errors:
        pid = os.posix_spawnp(command[0], command, os.environ, setpgroup=0, file_actions=[
            (os.POSIX_SPAWN_DUP2, output.fileno(), 1),
            (os.POSIX_SPAWN_DUP2, errors.fileno(), 2)])
        def timeout(_signum, _frame):
            raise subprocess.TimeoutExpired(command, 600)
        previous = signal.signal(signal.SIGALRM, timeout); signal.alarm(600)
        try:
            _, status, usage = os.wait4(pid, 0)
        except BaseException:
            try: os.killpg(pid, signal.SIGKILL)
            except ProcessLookupError: pass
            os.waitpid(pid, 0)
            raise
        finally:
            signal.alarm(0); signal.signal(signal.SIGALRM, previous)
        output.seek(0); errors.seek(0)
        return os.waitstatus_to_exitcode(status), output.read().decode(), errors.read().decode(), usage


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lake', required=True, type=Path)
    parser.add_argument('--core-tools-built-from', required=True)
    parser.add_argument('--artifacts', required=True, type=Path)
    parser.add_argument('--rounds', type=int, default=11)
    args = parser.parse_args(); assert args.rounds >= 7
    out = args.artifacts.resolve(); out.mkdir(parents=True, exist_ok=False)
    lake = args.lake.absolute()
    os.chdir(ROOT)
    built = subprocess.check_output(['git', 'rev-parse', args.core_tools_built_from], text=True).strip()
    assert not subprocess.check_output(['git', 'diff', built, 'HEAD', '--', 'core'], text=True)
    assert not subprocess.check_output(['git', 'status', '--porcelain', '--',
        'core', 'surface/tools', 'surface/vive', 'surface/bench'], cwd=ROOT, text=True).strip()
    cpu = min(os.sched_getaffinity(0)); os.sched_setaffinity(0, {cpu})
    tools = ROOT / 'core/.lake/build/bin'
    report = dict(status='running', core_tools_built_from=built, source_revision=subprocess.check_output(
        ['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip(), cpu=cpu, rounds=args.rounds,
        ordering_seed=7319, fixtures=FIXTURES, treatments={}, preflight=[], samples=[],
        scope='Warm-dependency fresh-process public commands and object pipeline; no clean-toolchain, cold-cache, whole-agent or deployment claim.')

    def save():
        temp = out / 'report.tmp'; temp.write_text(json.dumps(report, indent=2) + '\n')
        temp.replace(out / 'report.json')

    def norm(value):
        return str(value).replace(str(out), '$RUNS').replace(str(lake), '$LAKE').replace(str(ROOT), '$VIVE_ROOT')

    jobs = []
    for name, fixture in FIXTURES.items():
        for engine in ('interpreted', 'compiled'):
            directory = out / (name + '-' + engine); directory.mkdir()
            core = directory / 'emitted.vive'; c = directory / 'generated.c'; obj = directory / 'generated.o'
            shared = ['--core-query', engine, '--lake', lake]
            query = [ROOT / 'surface/vive', 'core-api', ROOT / fixture['provider'], *shared]
            emit = [ROOT / 'surface/vive', 'emit-core-export', ROOT / fixture['source'],
                '--core-library', ROOT / fixture['provider'], '--entry', fixture['entry'],
                '--calls', 'inline', '--output', core, '--map', directory / 'emitted.map.json', *shared]
            stages = [(emit, None), ([tools / 'vive', 'check', core], None),
                      ([tools / 'nativeC', 'export', core, 'surface_export', 'vive_timed'], c),
                      (['clang-18', '-std=c11', '-O2', '-I', ROOT / 'core/runtime', '-c', c, '-o', obj], None)]
            for treatment, commands in [('query', [(query, None)]), ('emit', [(emit, None)]), ('pipeline', stages)]:
                key = name + '-' + engine + '-' + treatment
                report['treatments'][key] = [[norm(a) for a in cmd] for cmd, _ in commands]
                jobs.append((key, commands))

    def execute(key, commands, round_index):
        usage_before = resource.getrusage(resource.RUSAGE_CHILDREN)
        started = time.perf_counter_ns(); stages = []; stdout = ''
        for index, (command, destination) in enumerate(commands):
            before = time.perf_counter_ns()
            code, stdout, stderr, usage = measured_process(command)
            elapsed = time.perf_counter_ns() - before
            assert code == 0 and not stderr, (key, index, code, stderr)
            if destination is not None: destination.write_text(stdout)
            stages.append(dict(stage=index, elapsed_ns=elapsed, peak_rss_kib=usage.ru_maxrss,
                               stdout_bytes=len(stdout.encode()), exit_code=code))
        elapsed = time.perf_counter_ns() - started
        usage_after = resource.getrusage(resource.RUSAGE_CHILDREN)
        row = dict(id=key, round=round_index, elapsed_ns=elapsed,
                   child_cpu_seconds=(usage_after.ru_utime + usage_after.ru_stime -
                                      usage_before.ru_utime - usage_before.ru_stime),
                   max_stage_rss_kib=max(s['peak_rss_kib'] for s in stages), stages=stages)
        report['samples' if round_index >= 0 else 'preflight'].append(row); save()
        return stdout

    try:
        report['tools'] = {name:subprocess.check_output(cmd, cwd=ROOT, text=True).strip() for name, cmd in {
            'lake':[str(lake), '--version'], 'clang':['clang-18', '--version']}.items()}
        queries = {}
        for key, commands in jobs:
            output = execute(key, commands, -1)
            if key.endswith('-query'): queries[key] = json.loads(output)
        report['matched_outputs'] = {}
        for name in FIXTURES:
            assert queries[name + '-interpreted-query'] == queries[name + '-compiled-query']
            sides = [out / (name + '-' + engine) for engine in ('interpreted', 'compiled')]
            facts = {}
            for filename in ('emitted.vive', 'emitted.map.json', 'generated.c'):
                left, right = [(p / filename).read_bytes() for p in sides]
                assert left == right, (name, filename)
                facts[filename] = len(left)
            # Object files may embed different compilation-unit paths. Record
            # both sizes; semantic comparison uses Core/C and independent tests.
            facts['object_bytes'] = [(p / 'generated.o').stat().st_size for p in sides]
            report['matched_outputs'][name] = facts
        rng = random.Random(7319)
        for i in range(args.rounds):
            order = list(jobs); rng.shuffle(order)
            for key, commands in order: execute(key, commands, i)
        report['summary'] = {}
        for key, _ in jobs:
            rows = [r for r in report['samples'] if r['id'] == key]
            assert len(rows) == args.rounds
            report['summary'][key] = {field:statistics.median(r[field] for r in rows)
                for field in ('elapsed_ns', 'child_cpu_seconds', 'max_stage_rss_kib')}
        report['status'] = 'passed'; save()
        for name in FIXTURES:
            for treatment in ('query', 'emit', 'pipeline'):
                values = [report['summary'][name + '-' + e + '-' + treatment]['elapsed_ns'] / 1e6
                          for e in ('interpreted', 'compiled')]
                print(name, treatment, *[round(v, 3) for v in values], 'ms', round(values[0] / values[1], 2), 'x')
    except BaseException:
        report['status'] = 'failed'; save(); raise


if __name__ == '__main__': main()
