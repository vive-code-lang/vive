"""Collect the registered 4096-by-4096 AllRGB and AllYUV source-graph instructions."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
from prepare import EDITION, ORIGINAL, ROOT, WIRE, prepare

FIELDS = ('name', 'format', 'rate', 'duration', 'direction', 'frames', 'threads')


def selection(region, edition, all_rows):
    old = [r for r in ORIGINAL['profiles'] if r['region'] == region]
    if edition == 'historical':
        rows = old if all_rows else [r for r in old if r['post'] == 27048 and r['filter'] == 'allrgb'
                                     and r['role'] in (('held', 'new') if region == 'row' else ('stock', 'new'))]
        return [r | {'program': EDITION[r['post']].get(r['role'], 'stock')} for r in rows]
    filters = ('allrgb', 'allyuv') if all_rows else ('allrgb',)
    arms = ('before', 'after') if region == 'row' else ('stock', 'before', 'after')
    return [{'program': arm, 'role': arm, 'region': region, 'filter': name}
            for name in filters for arm in arms]


def arguments(wire):
    return [str(wire[field]) for field in FIELDS]


def observe(cmd, expected):
    proc = subprocess.Popen(list(map(str, cmd)), stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    stdout, stderr = proc.communicate()
    if proc.returncode:
        raise RuntimeError(f"{cmd}\n{stderr.decode(errors='replace')}")
    wire = json.loads(stdout)
    if wire != expected:
        raise ValueError((cmd, expected, wire))
    return proc.pid, wire


def profile(row, program, out, affinity):
    shape, region = row['filter'], row['region']
    name = '-'.join(str(row[k]) for k in ('post', 'role', 'filter', 'region') if k in row)
    path = out / (name + '.cg')
    marker = 'vive_' + shape + '_row' if region == 'row' else shape + '_fill_picture'
    flags = [] if region == 'whole' else ['--collect-atstart=no', '--toggle-collect=' + marker]
    expected = WIRE['outputs'][shape]
    argv = [*affinity, 'valgrind', '--tool=callgrind', *flags, '--callgrind-out-file=' + str(path),
            str(program), *arguments(expected)]
    pid, wire = observe(argv, expected)
    data = {}
    with path.open() as stream:
        for line in stream:
            key, _, value = line.partition(':')
            if key in ('pid', 'cmd', 'events', 'totals'):
                data[key] = value.strip()
    if int(data['pid']) != pid or data['events'] != 'Ir' or data['cmd'].split() != [str(program), *arguments(expected)]:
        raise ValueError((path, data))
    count = int(data['totals'])
    return row | {'fresh_Ir': count, 'marker': marker if region != 'whole' else None,
                  'rows_per_frame': 4096, 'pid': pid, 'argv': argv, 'output': wire,
                  'difference_Ir': count - row['original_ir'] if 'original_ir' in row else None}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('region', choices=('row', 'paint', 'whole'))
    parser.add_argument('--edition', choices=('historical', 'shipping'), default='historical')
    parser.add_argument('--all', action='store_true', help='run every original region or both frozen filter shapes')
    parser.add_argument('--history-only', action='store_true', help='read the retained original Callgrind headers and totals')
    parser.add_argument('--check-only', action='store_true')
    parser.add_argument('--sources-only', action='store_true')
    parser.add_argument('--prepare-only', action='store_true')
    parser.add_argument('--cache', type=Path, default=ROOT / '.research-cache/benchmark-allrgb-profiles')
    parser.add_argument('--repo', type=Path, default=ROOT)
    parser.add_argument('--sdk', type=Path, help='FFmpeg 8.1.1 builtin stock SDK and static libraries')
    parser.add_argument('--archive', type=Path, help='upstream FFmpeg 8.1.1 source archive for a cold SDK')
    parser.add_argument('--before-core', type=Path)
    parser.add_argument('--after-core', type=Path)
    parser.add_argument('--cc', default='clang')
    parser.add_argument('--lake', default='lake')
    parser.add_argument('--jobs', type=int, default=4)
    parser.add_argument('--cpu', type=int)
    parser.add_argument('--artifacts', type=Path)
    args = parser.parse_args()
    args.cache, args.repo = args.cache.resolve(), args.repo.resolve()
    with tempfile.TemporaryDirectory(prefix='vive-registered-allrgb-') as tmp:
        out = (args.artifacts or Path(tmp)).resolve()
        out.mkdir(parents=True, exist_ok=True)
        result = {'region': args.region, 'edition': args.edition}
        rows = selection(args.region, args.edition, args.all)
        if args.history_only:
            result['edition'] = 'historical'
            result['originals'] = [r for r in ORIGINAL['profiles'] if r['region'] == args.region]
        else:
            labels = sorted({r['program'] for r in rows})
            start = time.perf_counter_ns()
            actors = prepare(args, labels)
            result['prepare_wall_ns'] = time.perf_counter_ns() - start
            result['products'] = {k: str(v) for k, v in actors.items()}
            if not (args.sources_only or args.prepare_only):
                affinity = ['taskset', '-c', str(args.cpu)] if args.cpu is not None else []
                checks = []
                controls = [*WIRE['outputs'].values(), *WIRE['controls']] if args.check_only or args.all else [WIRE['controls'][0]]
                for label, program in actors.items():
                    for wire in controls:
                        pid, output = observe([*affinity, program, *arguments(wire)], wire)
                        checks.append({'program': label, 'pid': pid, 'output': output})
                result['checks'] = checks
                if not args.check_only:
                    result['profiles'] = [profile(r, actors[r['program']], out, affinity) for r in rows]
        (out / 'report.json').write_text(json.dumps(result, indent=2) + '\n')
        print(json.dumps(result))


if __name__ == '__main__':
    main()
