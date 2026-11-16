"""Measure complete public Surface interface commands across edits of a diamond import."""
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
from time import perf_counter_ns

HERE = Path(__file__).resolve().parent
ROOT = Path(os.environ.get('VIVE_BENCH_CHECKOUT', HERE.parents[3])).resolve()
sys.path.insert(0, str(ROOT))
from benchmarks.process_memory import RssLauncher, rss_bytes
ROOTS = ('entry', 'left', 'right', 'units', 'other')
SHARED = ('entry', 'left', 'right', 'units')
CASES = {
    'original': (None, None, None, (), ()),
    'private-units': ('units', 'n + 1', 'n + 2', SHARED, ()),
    'public-units': ('units', 'N = 0..7', 'N = 0..8', SHARED, SHARED),
    'other-private': ('other', 'n + 2', 'n + 1', ('entry', 'other'), ()),
    'broken-provider': ('units', 'module units;', 'module typo;', SHARED, ('units',)),
    'restored': ('units', 'n + 1', 'n + 2', (), ()),
}


def save(path, value):
    path.write_text(json.dumps(value, indent=2) + '\n')


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def metric(elapsed, user, system, rss):
    return dict(wall_ns=elapsed, user_ns=round(user * 1e9), system_ns=round(system * 1e9),
                process_cpu_ns=round((user + system) * 1e9), peak_rss_bytes=rss)


def measure(operation):
    start = perf_counter_ns()
    result = operation()
    return result, {'wall_ns': perf_counter_ns() - start}


def cold(entry, prefix, launcher=None):
    args = [ROOT/'surface/vive', 'api', entry]
    with prefix.with_suffix('.stdout').open('xb') as out, prefix.with_suffix('.stderr').open('xb') as err:
        start = perf_counter_ns()
        with subprocess.Popen(launcher.command(args) if launcher else args, stdout=out, stderr=err) as child:
            _, status, usage = os.wait4(child.pid, 0)
            elapsed = perf_counter_ns() - start
            child.returncode = os.waitstatus_to_exitcode(status)
        if launcher:
            record = dict(status=child.returncode, peak_rss_bytes=launcher.peak_bytes())
        else:
            record = dict(status=child.returncode, **metric(elapsed, usage.ru_utime, usage.ru_stime, rss_bytes(usage.ru_maxrss)))
    save(prefix.with_suffix('.json'), record)


def warm(entry):
    from surface.tools.native_frontend import Diagnostic, request
    def observe():
        try:
            return 0, request('api',path=str(entry)), None
        except Diagnostic as error:
            return 2, None, {'status':'rejected','diagnostic':error.record()}
    (status, value, error), cost = measure(observe)
    return status, (json.dumps(value)+'\n' if value is not None else ''), (json.dumps(error)+'\n' if error else ''), cost


def capture(entry):
    from surface.tools import edit
    data, _ = edit.read_source(entry)
    return edit.source_graph(entry, data)


def revision(captured):
    from surface.tools.edit import source_revision
    return source_revision(*captured)


def rebuild(entry):
    from surface.tools.native_frontend import Diagnostic, request
    try:
        captured = capture(entry)
        request('check', path=str(entry))
    except Diagnostic as error:
        return None, error.record()
    return captured, None


def mutate(source, case):
    provider, old, new = CASES[case][:3]
    if provider:
        path = source/f'{provider}.vive'
        original = path.read_text()
        require(original.count(old) == 1, f'ambiguous edit of {path.name}')
        path.write_text(original.replace(old, new))
        if case == 'restored':
            path.write_text(original)


def study(directory, rounds, compiler_revision):
    inputs = ROOT/'surface/tests/modules/fixtures'
    source = directory/'inputs'
    launcher = RssLauncher(directory)
    subprocess.run(launcher.command(['true']), check=True)
    empty_rss = launcher.peak_bytes()
    shutil.copytree(inputs, source)
    # Warm the native request stream independently of fresh-process launches.
    warm(source/'entry.vive')
    baseline = {}
    for name in ROOTS:
        cached, error = rebuild(source/f'{name}.vive')
        require(not error, str(error))
        baseline[name] = dict(graph=cached[0], revision=revision(cached))
    for case_index, case in enumerate(CASES):
        for path in inputs.glob('*.vive'):
            shutil.copyfile(path, source/path.name)
        mutate(source, case)
        for index, name in enumerate(ROOTS):
            entry = source/f'{name}.vive'
            dest = directory/case/name
            dest.mkdir(parents=True)
            (current, error), load_cost = measure(lambda: rebuild(entry))
            fresh, freshness_cost = measure(baseline[name]['graph'].unchanged)
            source_revision = revision(current) if current is not None else None
            details = dict(name=name, case=case, source_files=sorted(current[0].sources()) if current else None,
                           revision=source_revision, previous_revision=baseline[name]['revision'],
                           retained_graph_fresh=fresh, checked_diagnostic=error, load=load_cost, freshness=freshness_cost)
            save(dest/'graph.json', details)
            for index_round in range(rounds):
                names = ['cold-a', 'warm', 'cold-b', 'rss']
                if (index + index_round + case_index) % 2:
                    names.reverse()
                for arm in names:
                    prefix = dest/f'{arm}-{index_round}'
                    if arm == 'warm':
                        status, stdout, stderr, cost = warm(entry)
                        prefix.with_suffix('.stdout').write_bytes(stdout.encode())
                        prefix.with_suffix('.stderr').write_bytes(stderr.encode())
                        record = dict(status=status, **cost)
                        save(prefix.with_suffix('.json'), record)
                    else:
                        cold(entry, prefix, launcher if arm == 'rss' else None)
    save(directory/'meta.json', dict(platform=platform.platform(), python=sys.version, executable=sys.executable,
          filesystem_cache='uncontrolled', empty_command_peak_rss_bytes=empty_rss, rounds=rounds, cases=list(CASES), roots=list(ROOTS),
          compiler_revision=compiler_revision, warm_clock='persistent native server round-trip, wall time'))


def module_graph(root, directory, args):
    from .reader import inspect
    revision = subprocess.check_output(['git', '-C', root, 'rev-parse', 'HEAD'], text=True).strip()
    study(directory, args.rounds, revision)
    return inspect(directory)


if __name__ == '__main__':
    directory = Path(sys.argv[1]).resolve()
    directory.mkdir()
    study(directory, int(sys.argv[2]), sys.argv[3])
    sys.path.insert(0, str(HERE))
    from reader import inspect
    print(json.dumps(inspect(directory), indent=2))
