"""Measure installed qpel callbacks and complete FFmpeg decodes on a Linux CPU pair."""
import argparse
import itertools
import json
import os
from pathlib import Path
import statistics
import subprocess
import time

HERE = Path(__file__).resolve().parent
FILMS = ('CVMANL2_TOSHIBA_B.264', 'CAMANL2_TOSHIBA_B.264', 'camp_mot_mbaff0_full.26l')


def write(path, data):
    path.write_text(json.dumps(data, indent=2) + '\n')


def ticks(cpu):
    for line in Path('/proc/stat').read_text().splitlines():
        if line.startswith(f'cpu{cpu} '):
            times = list(map(int, line.split()[1:9]))
            return sum(times), times[3] + times[4]
    raise ValueError(cpu)


def child(cmd, cpu, table=None):
    start = time.monotonic_ns()
    proc = subprocess.Popen(cmd, stdout=subprocess.PIPE if table else subprocess.DEVNULL,
                            stderr=subprocess.PIPE)
    mask = sorted(os.sched_getaffinity(proc.pid))
    stdout = proc.stdout.read() if proc.stdout else None
    stderr = proc.stderr.read()
    pid, status, usage = os.wait4(proc.pid, 0)
    elapsed = time.monotonic_ns() - start
    proc.returncode = os.waitstatus_to_exitcode(status)
    assert not proc.returncode and not stderr and mask == [cpu], (cmd, proc.returncode, stderr, mask)
    result = {'pid': pid, 'affinity': mask, 'elapsed_ns': elapsed,
              'cpu_ns': round((usage.ru_utime + usage.ru_stime) * 1e9),
              'user_s': usage.ru_utime, 'system_s': usage.ru_stime}
    if table:
        table.write_bytes(stdout)
        cells = [list(map(int, row.split())) for row in stdout.splitlines()]
        assert len(cells) == 96
        result['ns_per_callback'] = {f'{depth}/{side}/{phase}/{sign}': ns / calls
                                     for depth, side, phase, sign, calls, ns in cells}
    return result


def measure(out, programs, args, run):
    orders = list(itertools.permutations(programs))
    quota, extra = divmod(args.groups, len(orders))
    if not quota or extra:
        raise ValueError(f'--groups must be a positive multiple of {len(orders)}')
    used = dict.fromkeys(orders, 0)
    history, accepted = [], []
    deadline = time.monotonic() + 1200
    for order in itertools.cycle(orders):
        if time.monotonic() > deadline:
            raise TimeoutError(f'{out}: admitted {len(accepted)} of {args.groups}')
        if used[order] == quota:
            continue
        before = ticks(args.sibling)
        children = {arm: run(arm, len(history)) for arm in order}
        after = ticks(args.sibling)
        elapsed = after[0] - before[0]
        idle = (after[1] - before[1]) / elapsed if elapsed else 0
        ok = idle >= .95 and all(t['cpu_ns'] >= .95*t['elapsed_ns'] for t in children.values())
        group = {'order': order, 'children': children, 'sibling_idle': idle, 'admitted': ok}
        history.append(group)
        write(out / 'groups.json', history)
        if ok:
            accepted.append(children)
            used[order] += 1
            if len(accepted) == args.groups:
                return accepted, len(history)


def field(rows, key):
    arms = rows[0]
    medians = {a: statistics.median(row[a][key] for row in rows) for a in arms}
    ratios = {}
    for a in arms:
        if a == 'packed':
            continue
        values = [row['packed'][key] / row[a][key] for row in rows]
        q1, median, q3 = statistics.quantiles(values, method='inclusive')
        ratios[a] = {'median': median, 'q1': q1, 'q3': q3}
    return {'median': medians, 'paired_packed_over': ratios}


def kernels(args):
    programs = {}
    for arm, archive in [('native', None), ('scalar', args.previous), ('packed', args.packed)]:
        exe = args.out / arm
        cmd = [args.cc, '-std=c11', '-O3', '-DHAVE_AV_CONFIG_H', f'-DCHECKED={int(bool(archive))}',
               '-I', args.stock_build, '-I', args.stock_build/'src', '-I', HERE,
               HERE/'fractional_bench.c', '-o', exe]
        if archive:
            cmd.append(archive)
        cmd += [f'-L{args.stock_build}/libavcodec', f'-L{args.stock_build}/libavutil',
                '-lavcodec', '-lavutil', '-lm', '-latomic', '-pthread', '-lz', '-ldl']
        subprocess.run(cmd, check=True)
        write(args.out / (arm + '-compile.json'), list(map(str, cmd)))
        programs[arm] = exe

    for depth, calls in [(8, 3200), (10, 640)]:
        folder = args.out / str(depth)
        folder.mkdir(exist_ok=True)
        ref = folder / 'native-reference.bin'
        subprocess.run([programs['native'], str(calls), str(depth), ref], capture_output=True, check=True)
        pixels = ref.read_bytes()

        def run(arm, index):
            name = f'{index}-{arm}'
            raw = folder / (name + '.bin')
            result = child([programs[arm], str(calls), str(depth), raw], args.cpu, folder/(name + '.txt'))
            assert raw.read_bytes() == pixels, (depth, arm, index)
            return result

        rows, attempts = measure(folder, programs, args, run)
        times = [{a: result['ns_per_callback'] for a, result in group.items()} for group in rows]
        cells = {key: field(times, key) for key in times[0]['native']}
        write(folder / 'summary.json', {'calls_per_slot': calls, 'complete_row_bytes': len(pixels),
                                        'admitted': len(rows), 'attempted': attempts, 'cells': cells})
        print('kernel', depth, len(rows), attempts, flush=True)


def decoders(args):
    programs = {'stock': args.stock, 'native-luma': args.native_luma,
                'scalar': args.previous, 'packed': args.packed}
    for film in FILMS:
        d = args.out / film
        d.mkdir(exist_ok=True)
        argv = ['-nostdin', '-hide_banner', '-loglevel', 'error', '-xerror', '-err_detect', 'explode',
                '-threads', '1', '-i', args.samples/film, '-map', '0:v:0', '-threads', '1',
                '-c:v', 'rawvideo', '-f', 'rawvideo', 'pipe:1']
        original = None
        for arm, exe in programs.items():
            p = subprocess.run([exe, *argv], capture_output=True, check=True)
            assert not p.stderr and p.stdout
            if arm == 'stock':
                original = p.stdout
                (d / 'original.raw').write_bytes(original)
            else:
                assert p.stdout == original, (film, arm)

        def run(arm, _index):
            return child([programs[arm], *argv], args.cpu)

        rows, attempts = measure(d, programs, args, run)
        result = {'film': film, 'argv': list(map(str, argv)), 'programs': {k: str(v) for k, v in programs.items()},
                  'complete_bytes_equal_stock': len(original), 'admitted': len(rows), 'attempted': attempts,
                  'cpu_ns': field(rows, 'cpu_ns'), 'elapsed_ns': field(rows, 'elapsed_ns')}
        write(d / 'summary.json', result)
        print(film, result['cpu_ns'], flush=True)


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('kind', choices=['kernel', 'decode'])
    for name in ('previous', 'packed', 'out'):
        p.add_argument('--' + name, type=Path, required=True)
    for name in ('stock-build', 'stock', 'native-luma', 'samples'):
        p.add_argument('--' + name, type=Path)
    p.add_argument('--cpu', type=int, required=True)
    p.add_argument('--sibling', type=int, required=True)
    p.add_argument('--groups', type=int, required=True)
    p.add_argument('--cc', default='clang')
    args = p.parse_args()
    required = ('stock_build',) if args.kind == 'kernel' else ('stock', 'native_luma', 'samples')
    if any(getattr(args, name) is None for name in required):
        p.error(f'{args.kind} requires ' + ', '.join('--' + k.replace('_', '-') for k in required))
    os.sched_setaffinity(0, {args.cpu})
    args.out.mkdir(parents=True, exist_ok=True)
    (kernels if args.kind == 'kernel' else decoders)(args)
