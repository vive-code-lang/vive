"""Replay the paired frame/cursor compiler process peaks with both original and native launchers."""
import argparse
import csv
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.process_memory import RssLauncher
sys.path.insert(0, str(HERE.parent/'footprints'))
from objects import git_files

MIB = 1024 * 1024


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    result = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(result)
    return result


layout = load('frame_cursor_layout', HERE/'run.py')
BENCH = Path('core/bench')
OPT = BENCH/'optimizer'
PRODUCER = OPT/'value-ranges/measure_compile.py'
SCALING = OPT/'scaling/run.py'
SHARED = [PRODUCER, SCALING, OPT/'value-ranges/interleave.vive', OPT/'value-ranges/walk.vive',
          OPT/'value-ranges/split.vive', OPT/'call-bounds/weave.vive', OPT/'span-window/walk.vive',
          BENCH/'algorithms/search.vive', BENCH/'algorithms/stable.vive', BENCH/'algorithms/heap.vive',
          BENCH/'owned-collections/map.vive', BENCH/'owned-collections/set.vive', BENCH/'owned-collections/records.vive',
          BENCH/'ordinary/walk.vive',
          Path('core/std')]
EXTRA = {
    'entry-spans': [('required_frame','frames','frame'), ('written_first','frames','written_first'),
                    ('extreme_frame','frames','huge'), ('empty_recovery','frames','recover'),
                    ('borrowed_limit','port','limit_action'), ('borrowed_cursor','port','backward_next'),
                    ('fixed_observe','reads','observe'), ('nineteen','many','many'), ('sixty_seven','long','long_pick')],
    'fixed-loads': [('borrowed_limit','port','limit_action'), ('borrowed_cursor','port','backward_next'),
                    ('distinct_handlers','reads','observe'), ('two_descriptors','reads','extents'),
                    ('nineteen','many','many'), ('sixty_seven','long','long_pick'),
                    ('borrowed_owner','reads','borrowed'), ('nonzero_start','reads','picked')],
}


def stage(family, repo, cache):
    cores, driver, ports, evidence = layout.stage(family, repo, cache, {})
    record = evidence/'compile.tsv'
    if not record.is_file():
        files = [*SHARED, OPT/family/'results/compile.tsv']
        if family == 'entry-spans':
            files.append(OPT/'entry-spans/frames.vive')
        git_files(repo, layout.SOURCES[family]['source_revision'], list(map(str, files)), driver)
    return cores, driver, ports, record


def requests(family, driver, ports, generated):
    producer = load('historical_frame_compiler', driver/PRODUCER)
    fixed = driver/OPT/'fixed-loads'
    fixtures = load('fixed_read_inputs', fixed/'check.py')
    generated.mkdir(parents=True, exist_ok=True)
    paths = {'frames':driver/OPT/'entry-spans/frames.vive', 'reads':fixed/'reads.vive',
             'port':ports/'native_query/borrowed.vive', 'many':generated/'many.vive', 'long':generated/'long_pick.vive'}
    paths['many'].write_text(fixtures.many())
    paths['long'].write_text(fixtures.long_pick())
    extra = [(label, paths[kind], entry) for label, kind, entry in EXTRA[family]]
    commands = producer.requests(ports)
    commands.update({label:['export', path, entry, 'vive_check'] for label, path, entry in extra})
    return commands, extra


def table(path):
    with path.open() as stream:
        rows = list(csv.DictReader(stream, delimiter='\t'))
    return [dict(trial=int(r['trial']), case=r['case'], position=int(r['position']), compiler=r['compiler'],
                 cpu=int(r['cpu']), wall_ms=float(r['wall_ms']), cpu_ms=float(r['cpu_ms']), peak_mib=float(r['peak_mib']))
            for r in rows]


def original_order(rows):
    return [(row['trial'], row['case'], row['position'], row['compiler']) for row in rows]


def python_panel(args, driver, ports, out, cpu, compilers, commands, extra, archived, measure):
    if args.full:
        destination = out/'python.tsv'
        argv = [sys.executable, '-I', '-S', driver/PRODUCER, '--parent', compilers['parent'],
                '--candidate', compilers['candidate'], '--ports', ports, '--cpu', str(cpu), '--out', destination]
        for label, path, entry in extra:
            argv.extend(['--export', label, path, entry])
        subprocess.run(argv, check=True)
        rows = table(destination)
        if original_order(rows) != original_order(archived):
            raise ValueError('Compiler requests or alternating arm order differ from the original table')
        return rows

    specific = 'required_frame' if args.family == 'entry-spans' else 'distinct_handlers'
    selected = {'core_walk', 'query_cursor', 'nineteen', specific}
    rows = []
    for row in archived:
        if row['trial'] >= 2 or row['case'] not in selected:
            continue
        status, wall, cpu_ms, peak = measure([compilers[row['compiler']], *commands[row['case']]])
        if status:
            raise ValueError((row['case'], status))
        rows.append(dict(row, cpu=cpu, wall_ms=wall, cpu_ms=cpu_ms, peak_mib=peak))
    return rows


def output_controls(rows, commands, compilers, launcher, output_dir):
    controls = []
    for label in dict.fromkeys(row['case'] for row in rows):
        for role, exe in compilers.items():
            argv = [exe, *commands[label]]
            result = subprocess.check_output(argv)
            if subprocess.check_output(launcher.command(argv)) != result:
                raise ValueError((label, role, 'native launcher changed compiler output'))
            if output_dir:
                dest = output_dir/role/(label+'.c')
                dest.parent.mkdir(parents=True, exist_ok=True)
                dest.write_bytes(result)
            controls.append(dict(case=label, compiler=role, stdout_bytes=len(result)))
    return controls


def native_peak(launcher, argv):
    subprocess.run(launcher.command(argv), stdout=subprocess.DEVNULL, check=True)
    return launcher.peak_bytes() / MIB


def launcher_controls(measure, launcher, candidate, commands):
    probes = {'empty': ['true'], 'ordinary_walk': [candidate, *commands['core_walk']],
              'owned_map': [candidate, *commands['owned_map']]}
    controls = []
    for size in (0, 32 * MIB):
        held = bytearray(size)
        for page in range(0, size, os.sysconf('SC_PAGE_SIZE')):
            held[page] = 1
        for name, argv in probes.items():
            status, _, _, peak = measure(argv)
            if status:
                raise ValueError((name, status))
            controls.append(dict(held_bytes=size, case=name, python_peak_mib=peak,
                                 native_peak_mib=native_peak(launcher, argv)))
        del held
    return controls


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('family', choices=EXTRA)
    parser.add_argument('--repo', type=Path, default=ROOT)
    parser.add_argument('--cache', type=Path, default=Path(os.environ.get('VIVE_FRAME_CURSOR_RSS_CACHE',
                       Path(tempfile.gettempdir())/'vive-frame-cursor-rss')))
    parser.add_argument('--artifacts', type=Path)
    parser.add_argument('--cpu', type=int)
    parser.add_argument('--cc', default='cc')
    parser.add_argument('--lake', default='lake')
    parser.add_argument('--full', action='store_true')
    parser.add_argument('--stage-only', action='store_true')
    args = parser.parse_args()
    cache = args.cache.resolve()
    cores, driver, ports, archive = stage(args.family, args.repo, cache)
    if args.stage_only:
        return
    compilers = {role: core/'.lake/build/bin/nativeC' for role, core in cores.items()}
    for role, exe in compilers.items():
        if not exe.is_file():
            subprocess.run([args.lake, 'build', 'nativeC'], cwd=cores[role], check=True)
    commands, extra = requests(args.family, driver, ports, cache/'rss-inputs'/args.family)
    measure = load('historical_frame_measure', driver/SCALING).measure
    archived = table(archive)
    cpu = args.cpu if args.cpu is not None else min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    with tempfile.TemporaryDirectory(prefix='frame-cursor-rss-') as tmp:
        out = args.artifacts.resolve() if args.artifacts else Path(tmp)
        out.mkdir(parents=True, exist_ok=True)
        launcher = RssLauncher(out, args.cc)
        observed = python_panel(args, driver, ports, out, cpu, compilers, commands, extra, archived, measure)
        outputs = output_controls(observed, commands, compilers, launcher, out/'outputs' if args.artifacts else None)
        for row in observed:
            row['native_peak_mib'] = native_peak(launcher, [compilers[row['compiler']], *commands[row['case']]])
        calibration = launcher_controls(measure, launcher, compilers['candidate'], commands)
        source = layout.SOURCES[args.family]
        summary = dict(family=args.family, source=source['source_revision'], parent=source['parent'],
                       candidate=source['candidate'], cpu=cpu, archived_children=len(archived),
                       requests=len(set(row['case'] for row in observed)), python_observations=len(observed),
                       native_observations=len(observed), output_controls=len(outputs))
        if args.artifacts:
            report = dict(summary=summary, observations=observed, output_controls=outputs, launcher_controls=calibration)
            (out/'report.json').write_text(json.dumps(report, indent=2)+'\n')
        print(json.dumps(summary, indent=2))


if __name__ == '__main__':
    main()
