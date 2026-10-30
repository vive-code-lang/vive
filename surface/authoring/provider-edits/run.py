#!/usr/bin/env python3
"""Account for complete resource-edit validation and disclosed context costs."""
import argparse
import json
import os
from pathlib import Path
import random
import shutil
import statistics
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT))
from surface.bench.provider_queries import measured_process

HERE = Path(__file__).resolve().parent
STAGES = ('editor', 'export', 'admission', 'c', 'object')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lake', required=True, type=Path)
    parser.add_argument('--core-tools-built-from', required=True)
    parser.add_argument('--artifacts', required=True, type=Path)
    parser.add_argument('--rounds', default=11, type=int)
    parser.add_argument('--preflight-only', action='store_true')
    comparison = parser.add_mutually_exclusive_group()
    comparison.add_argument('--compare-rechecks', action='store_true')
    comparison.add_argument('--compare-engines', action='store_true')
    args = parser.parse_args(); assert args.rounds == 11
    import tiktoken
    assert tiktoken.__version__ == '0.12.0'
    encoders = {n:tiktoken.get_encoding(n) for n in ('cl100k_base', 'o200k_base')}
    git = lambda *a:subprocess.check_output(['git', *a], cwd=ROOT, text=True).strip()
    built = git('rev-parse', args.core_tools_built_from)
    assert not git('diff', built, 'HEAD', '--', 'core')
    paths = ['core', 'surface/compiler', 'surface/tools', 'surface/bench', str(HERE)]
    assert not git('status', '--porcelain', '--', *paths)
    out = args.artifacts.resolve(); out.mkdir(parents=True, exist_ok=False)
    lake = args.lake.absolute(); os.environ['LAKE'] = str(lake)
    os.chdir(ROOT)
    cpu = min(os.sched_getaffinity(0)); os.sched_setaffinity(0, {cpu})
    tasks = json.loads((HERE/'tasks.json').read_text())
    tools = ROOT/'core/.lake/build/bin'
    report = dict(format='complete-provider-edit-cost-v1', status='running',
        source_revision=git('rev-parse', 'HEAD'), core_tools_built_from=built,
        tokenizer='tiktoken '+tiktoken.__version__, cpu=cpu, rounds=args.rounds,
        ordering_seed=48107, tasks=tasks, compare_rechecks=args.compare_rechecks,
        compare_engines=args.compare_engines,
        commands={}, payloads={}, output_sizes={},
        preflight=[], samples=[], summary={}, conditions=[
            'Warm dependencies; fresh Python editor/export processes; one allowed CPU.',
            'Existing 15-second REST board collector remains active; no unrelated local builds/tests.',
            'Four Core source captures per editor sample; normal export also queries its provider.',
            'Child wait4 RSS is the maximum reported stage footprint, not whole concurrent memory.',
            'Phase instrumentation, JSON serialization and parent checks are included in total wall time.',
            'Absolute diagnostic only; no agent reasoning/schema, cold build, linking or runtime cost.',
            'No cache, public editor admission, new default or source-language ratio is established.'])

    def norm(value):
        return str(value).replace(str(out), '$RUNS').replace(str(lake), '$LAKE').replace(str(ROOT), '$VIVE_ROOT')

    def save():
        temp = out/'report.tmp'; temp.write_text(json.dumps(report, indent=2)+'\n')
        temp.replace(out/'report.json')

    jobs = {}
    for name, task in tasks.items():
        directory = out/name; directory.mkdir()
        core, c, obj = (directory/n for n in ('emitted.vive', 'generated.c', 'generated.o'))
        commands = [
            [sys.executable, HERE/'child.py', name, directory],
            [sys.executable, ROOT/'surface/vive', 'emit-core-export', directory/'client.vive',
                '--entry', 'run', '--core-library', directory/'provider.vive', '--lake', lake,
                '--calls', 'shared', '--output', core, '--map', directory/'emitted.map.json'],
            [tools/'vive', 'check', core],
            [tools/'nativeC', 'export', core, 'surface_export', 'vive_timed'],
            ['clang-18', '-std=c11', '-O2', '-I', ROOT/'core/runtime', '-c', c, '-o', obj]]
        if task['trusted_foreign']:
            commands[3] += ['--trust-foreign-module', directory/'provider.vive']
        profiles = [('checked', engine) for engine in ('interpreted', 'compiled')] if args.compare_engines else [
            (mode, 'interpreted') for mode in (('checked', 'sources') if args.compare_rechecks else ('checked',))]
        for mode, engine in profiles:
            suffix = engine if args.compare_engines else mode
            key = name+'-'+suffix if args.compare_rechecks or args.compare_engines else name
            selected = [commands[0]+[mode, engine],
                        commands[1]+['--core-query', engine], *commands[2:]]
            jobs[key] = name, mode, engine, directory, selected
            report['commands'][key] = [[norm(a) for a in cmd] for cmd in selected]

    def count_payload(data):
        # Counts are sums of distinct actual messages/contexts, with their
        # exact compact JSON spelling retained; no chat framing is guessed.
        serial = lambda x:json.dumps(x, separators=(',', ':'), ensure_ascii=False)
        parts = dict(requests=[serial(data['exchange'][i]) for i in (0, 2)],
            replies=[serial(data['exchange'][i]) for i in (1, 3)],
            surface_source=list(data['source_context'].values()),
            provider_source=list(data['provider_context'].values()),
            foreign_test_adapter=[data['extra_context']])
        counts = {}
        for name, enc in encoders.items():
            row = {k:sum(len(enc.encode(s, disallowed_special=())) for s in texts) for k, texts in parts.items()}
            row['exchange_subtotal'] = row['requests']+row['replies']
            row['source_subtotal'] = row['surface_source']+row['provider_source']+row['foreign_test_adapter']
            row['total_disclosed'] = row['exchange_subtotal']+row['source_subtotal']
            counts[name] = row
        return dict(parts=parts, counts=counts,
            bytes={k:sum(len(s.encode()) for s in texts) for k, texts in parts.items()})

    baseline = {}
    def execute(name, round_index):
        fixture, mode, engine, directory, commands = jobs[name]; task = tasks[fixture]
        for source, destination in task['files'].items():
            shutil.copyfile(ROOT/task['directory']/source, directory/destination)
        row = dict(id=name, round=round_index, stages=[])
        report['preflight' if round_index < 0 else 'samples'].append(row)
        started = time.perf_counter_ns()
        for label, command in zip(STAGES, commands, strict=True):
            before = time.perf_counter_ns()
            code, stdout, stderr, usage = measured_process(command)
            stage = dict(stage=label, elapsed_ns=time.perf_counter_ns()-before,
                child_cpu_seconds=usage.ru_utime+usage.ru_stime, peak_rss_kib=usage.ru_maxrss,
                exit_code=code, stdout_bytes=len(stdout.encode()), stderr=norm(stderr))
            row['stages'].append(stage)
            if code != 0 or stderr:
                stage['stdout'] = norm(stdout); save()
                raise AssertionError((name, label, code, stdout, stderr))
            if label == 'editor':
                data = json.loads(stdout)
                row['editor_phases'] = {k:data[k] for k in ('editor_wall_ns', 'editor_cpu_seconds',
                    'captures', 'other_editor_wall_ns', 'other_editor_cpu_seconds')}
                assert len(data['captures']) == 4
                payload = count_payload(data)
                if round_index < 0: report['payloads'][name] = payload
                else: assert report['payloads'][name] == payload, (name, 'payload drift')
            elif label == 'c':
                (directory/'generated.c').write_text(stdout)
        files = {n:(directory/n).read_bytes() for n in
                 ('emitted.vive', 'emitted.map.json', 'generated.c', 'generated.o')}
        if round_index < 0:
            if fixture in baseline:
                assert files == baseline[fixture], (name, 'recheck artifact difference')
            baseline[fixture] = files
            report['output_sizes'][name] = {n:len(b) for n,b in files.items()}
        else:
            assert files == baseline[fixture], (name, 'artifact drift')
        row.update(elapsed_ns=time.perf_counter_ns()-started,
            child_cpu_seconds=sum(s['child_cpu_seconds'] for s in row['stages']),
            max_stage_rss_kib=max(s['peak_rss_kib'] for s in row['stages']))
        save(); print(name, round_index, round(row['elapsed_ns']/1e6, 2), 'ms', flush=True)

    save()
    try:
        report['tools'] = {name:subprocess.check_output(cmd, text=True).strip() for name, cmd in {
            'lake':[str(lake), '--version'], 'clang':['clang-18', '--version']}.items()}
        for name in jobs: execute(name, -1)
        if args.compare_rechecks or args.compare_engines:
            variants = ('interpreted', 'compiled') if args.compare_engines else ('checked', 'sources')
            for fixture in tasks:
                left, right = [report['payloads'][fixture+'-'+m]['parts'] for m in variants]
                for field in ('replies', 'surface_source', 'provider_source', 'foreign_test_adapter'):
                    assert left[field] == right[field], (fixture, field, 'recheck payload difference')
            marker = 'query_engine' if args.compare_engines else 'recheck'
            report[marker+'_public_replies_and_context_equal'] = True
        if args.preflight_only:
            report['status'] = 'preflight-passed'; save(); return
        rng = random.Random(48107)
        for i in range(args.rounds):
            order = list(jobs); rng.shuffle(order)
            for name in order: execute(name, i)
        for name in jobs:
            rows = [r for r in report['samples'] if r['id'] == name]
            summary = {key:statistics.median(r[key] for r in rows) for key in
                       ('elapsed_ns', 'child_cpu_seconds', 'max_stage_rss_kib')}
            summary['stage_medians_ns'] = {s:statistics.median(
                next(t['elapsed_ns'] for t in r['stages'] if t['stage'] == s) for r in rows) for s in STAGES}
            summary['capture_median_ns'] = statistics.median(
                sum(c['wall_ns'] for c in r['editor_phases']['captures']) for r in rows)
            report['summary'][name] = summary
        report['status'] = 'passed'; save()
    except BaseException as error:
        report.update(status='failed', failure=norm(repr(error))); save(); raise


if __name__ == '__main__': main()
