#!/usr/bin/env python3
"""Time the registered PCM rechunk AVBSF with matched D-Cinema and raw audio commands."""
import argparse
from collections import Counter
import importlib.util
import json
import os
import subprocess
from pathlib import Path
from statistics import median, quantiles
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from model import ROOT
from run import Products

MODES = {'aligned': None, 'split': 'n=64:p=0', 'append': 'n=4096:p=0',
         'fractional': 'r=30000/1001:p=0'}
ORIGINAL_INPUT = Path('d-cinema/THX_Science_FLT_1920-partial.302')


def original_receiver(cache):
    path = cache / 'historical/sources/pcm-rechunk/ports/ffmpeg/bsf/pcm_rechunk/bench.py'
    spec = importlib.util.spec_from_file_location('rechunk_original_receiver', path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def fixtures(original, stock, sample, work, counts):
    with sample.open('rb') as source:
        header = source.read(4)
        frame = header + source.read(int.from_bytes(header[:2], 'big'))
    pcm = original.run([stock, '-v', 'error', '-f', 'daud', '-i', 'pipe:0',
                        '-c:a', 'pcm_s16le', '-f', 's16le', 'pipe:1'], frame)
    files = {}
    for size, frames in counts.items():
        film, raw = work / (size + '.302'), work / (size + '.s16le')
        film.write_bytes(frame * frames)
        length = film.stat().st_size // 12 * 12
        raw.write_bytes((pcm * (1 + length // len(pcm)))[:length])
        files[size] = film, raw
    return files


def command(mode, files):
    option = MODES[mode]
    if option is None:
        path, input_args, filter_args, fmt = files[0], ['-f', 'daud'], [], 'daud'
    else:
        path = files[1]
        input_args = ['-f', 's16le', '-ar', '96000', '-ch_layout', '5.1(side)']
        filter_args, fmt = ['-bsf:a', 'pcm_rechunk=' + option], 's16le'
    return path, ['-nostdin', '-v', 'error', '-y', *input_args, '-i', path, '-map', '0:a:0',
                  '-c:a', 'copy', *filter_args, '-f', fmt]


def packet_map(original, programs, files, size, mode, work):
    _, args = command(mode, files)
    reference = None
    for arm, exe in programs.items():
        if mode == 'aligned':
            # DAUD applies the filter in its muxer. Read the actual qualified output.
            qualified = work / f'{size}-{mode}-{arm}.qualified'
            trace = ['-v', 'error', '-f', 'daud', '-i', qualified, '-map', '0:a:0', '-c:a', 'copy']
        else:
            # Raw S16LE erases packet boundaries. Retain the identical registered BSF.
            trace = args[:-2]
        wire = original.run([exe, *trace, '-f', 'framecrc', 'pipe:1'])
        (work / f'{size}-{mode}-{arm}.framecrc').write_bytes(wire)
        if reference is None:
            reference = wire
        elif wire != reference:
            raise ValueError(f'{size}-{mode}: packet timing, size or CRC differs between arms')
    rows = [line.split(b',') for line in reference.splitlines() if line and not line.startswith(b'#')]
    durations = [int(row[3]) for row in rows]
    return {'packets': len(rows), 'payload_bytes': sum(int(row[4]) for row in rows),
            'samples': sum(durations), 'duration_counts': dict(sorted(Counter(durations).items())),
            'final_duration': durations[-1], 'trace_bytes_per_arm': len(reference)}


def time_case(original, programs, files, size, mode, rounds, cpu, sibling, work):
    path, args = command(mode, files)
    expected = path.read_bytes()
    for arm, exe in programs.items():
        data = original.run([exe, *args, 'pipe:1'])
        if data != expected:
            raise ValueError(f'{size}-{mode}: {arm} output differs from the complete input')
        (work / f'{size}-{mode}-{arm}.qualified').write_bytes(data)
    baseline, candidate = programs
    repeats = 4 if size == 'small' else 1
    pairs = []
    for index in range(rounds):
        order = (baseline, candidate) if index % 2 == 0 else (candidate, baseline)
        before = original.ticks(sibling)
        arms = {arm: original.measure([programs[arm], *args, os.devnull], repeats) for arm in order}
        after = original.ticks(sibling)
        pairs.append(dict(order=list(order), **arms,
                          sibling_total_idle_ticks=[after[i] - before[i] for i in range(2)]))
    ratios = [row[candidate]['cpu_ns'] / row[baseline]['cpu_ns'] for row in pairs]
    wall = [row[candidate]['wall_ns'] / row[baseline]['wall_ns'] for row in pairs]
    return {'size': size, 'path': mode, 'input_bytes': len(expected), 'cpu': cpu, 'sibling': sibling,
            'runs_per_arm_per_pair': repeats, 'complete_output_bytes_per_arm': len(expected),
            'paired_cpu_ratio_median': median(ratios),
            'paired_cpu_ratio_quartiles': quantiles(ratios, method='inclusive') if rounds > 1 else [],
            'paired_wall_ratio_median': median(wall),
            'median_ms': {a: median(t[a]['cpu_ns'] for t in pairs) / (1e6 * repeats) for a in programs},
            'sibling_total_idle_ticks': [sum(p['sibling_total_idle_ticks'][i] for p in pairs) for i in range(2)],
            'pairs': pairs}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--cache', type=Path, default=os.environ.get('VIVE_FFMPEG_CACHE'))
    p.add_argument('--input', type=Path, help='official THX_Science_FLT_1920-partial.302 FATE input')
    p.add_argument('--arm', action='append', default=[], metavar='NAME=PATH')
    p.add_argument('--compare-unification', action='store_true',
                   help='compare the same registered FFmpeg objects with before/after Core providers')
    p.add_argument('--original', action='store_true', help='466 large frames and the original 40 paired groups')
    p.add_argument('--rounds', type=int, help='paired groups per workload (default 2 or 40 with --original)')
    p.add_argument('--cpu', type=int, help='Linux CPU for the receiver and both registered products')
    p.add_argument('--job', action='append', choices=[f'{s}-{m}' for s in ('small', 'large') for m in MODES])
    p.add_argument('--artifacts', type=Path, help='retain all input, qualified output and samples in a new directory')
    a = p.parse_args()
    rounds = a.rounds if a.rounds is not None else (40 if a.original else 2)
    if rounds < 1:
        p.error('--rounds must be positive')
    cpu = a.cpu if a.cpu is not None else min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    siblings = Path(f'/sys/devices/system/cpu/cpu{cpu}/topology/thread_siblings').read_text()
    mask = int(siblings.replace(',', ''), 16)
    sibling, = (i for i in range(mask.bit_length()) if i != cpu and mask & 1 << i)
    if a.cache is None:
        common = subprocess.check_output(['git', '-C', ROOT, 'rev-parse', '--path-format=absolute',
                                          '--git-common-dir'], text=True).strip()
        a.cache = Path(common).parent / '.research-cache/ffmpeg'
    cache = a.cache.resolve()
    tools = Products(cache, dict(v.split('=', 1) for v in a.arm), {}, None)
    stock = tools.exe('stock', 'historical/pcm-rechunk/stock/ffmpeg')
    group, arms = ('pcm-rechunk-unification', ('before', 'after')) if a.compare_unification else (
        'pcm-rechunk', ('stock', 'vive'))
    programs = {arm: tools.exe(arm, f'historical/{group}/{arm}/ffmpeg') for arm in arms}
    sample = a.input or cache / 'samples' / ORIGINAL_INPUT
    original = original_receiver(cache)
    counts = {'small': 2, 'large': 466 if a.original else 32}
    with tempfile.TemporaryDirectory(prefix='vive-pcm-rechunk-') as temp:
        work = a.artifacts.resolve() if a.artifacts else Path(temp)
        if a.artifacts:
            work.mkdir(parents=True)
        sizes = {s: n for s, n in counts.items() if not a.job or any(j.startswith(s + '-') for j in a.job)}
        files = fixtures(original, stock, sample, work, sizes)
        cells = [time_case(original, programs, files[size], size, mode, rounds, cpu, sibling, work)
                 for size in sizes for mode in MODES if not a.job or f'{size}-{mode}' in a.job]
        # Inspect AVPacket timing and CRCs after all clock samples have finished.
        for cell in cells:
            cell['packet_map'] = packet_map(original, programs, files[cell['size']],
                                            cell['size'], cell['path'], work)
        receipt = {'upstream_fixture': str(ORIGINAL_INPUT), 'frames_by_size': sizes,
                   'products': tools.used,
                   'pairs_per_cell': rounds, 'timed_processes': sum(2 * rounds * c['runs_per_arm_per_pair']
                                                                   for c in cells),
                   'complete_compared_bytes': sum(2 * c['input_bytes'] for c in cells),
                   'cells': cells}
        out = json.dumps(receipt, indent=2) + '\n'
        (work / 'samples.json').write_text(out)
        sys.stdout.write(out)


if __name__ == '__main__':
    main()
