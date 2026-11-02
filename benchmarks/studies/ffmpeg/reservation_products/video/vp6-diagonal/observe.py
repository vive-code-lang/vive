#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Observe the registered VP6DSP callback and the original resident AVCodec products."""
import argparse
import filecmp
import gzip
import json
import os
from pathlib import Path
import random
import re
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent/'vp6'))
sys.path.insert(0, str(HERE.parents[2]))
from measure import functions, held_records, run_child
from host import activity, host, idle_enough, ticks
from reservation_products import studies

BLOCKS = HERE.parents[4]/'cases/ports/ffmpeg/video/video_vp6_diagonal/blocks.bin'


def subjects(args):
    study = studies()['vp6-diagonal']
    products = study.output(args.cache.resolve())
    if args.receiver == 'dsp':
        arms = {arm: products/arm/'dsp' for arm in study.manifest['arms']}
        return [(mode, mode, BLOCKS, arms) for mode in ('default', 'scalar')]
    films = ('alpha', 'ea-second', 'casino-avi') if args.mode == 'instructions' else ('alpha', 'ea-second')
    origins = ('git', 'official')
    dispatches = ('default', 'scalar')
    public_arms = study.manifest['arms']
    if args.mode == 'instructions' and not args.all_profiles:
        films = ('alpha',)
        origins = ('git',)
        dispatches = ('scalar',)
        public_arms = ('previous', 'after')
    if args.original:
        directory, client = ('products', 'sealed') if args.mode == 'instructions' else ('clock', 'decoder')
        return [(f'{origin}-{mode}-{film}', mode, args.original/'tapes'/origin/(film+'-file.pkt'),
                 {arm: args.original/directory/origin/arm/client for arm in ('prior', 'checked')})
                for origin in origins for mode in dispatches for film in films]
    inputs = {n: Path(v).resolve() for n, v in (e.split('=', 1) for e in args.input)}
    client = 'archive_profile' if args.mode == 'instructions' else 'archive_clock'
    programs = {arm: products/arm/client for arm in public_arms}
    return [('public-'+mode+'-'+film, mode, inputs[film], programs)
            for mode in dispatches for film in films]


def command(args, program, dispatch, data, action, profiler=()):
    if args.receiver == 'dsp':
        repeats = 128 if action == 'clock' else 4
        return [*profiler, program, dispatch, data, 'check' if action == 'check' else 'bench', str(repeats)]
    prefix = ['env', 'VP6_DIAG_CPU=0'] if dispatch == 'scalar' else []
    argv = [*prefix, *profiler, program, 'bench' if action == 'clock' else 'decode',
            data, '0', '0', str(args.frames), '-1']
    return argv+['2'] if action == 'clock' else argv


def qualify(args, directory, dispatch, data, programs):
    first = None
    rows = {}
    for arm, program in programs.items():
        output = directory/(arm+'.pixels')
        usage, lines = run_child(command(args, program, dispatch, data, 'check'), output, directory/(arm+'.check.log'))
        if args.receiver == 'original':
            held_records(lines, args.frames)
        if first is None:
            first = output
        elif not filecmp.cmp(first, output, shallow=False):
            raise ValueError(f'{arm} changes complete VP6 output')
        rows[arm] = {'complete_output_bytes': output.stat().st_size, 'process': usage}
    if args.receiver == 'original':
        stock = studies()['vp6-diagonal'].output(args.cache.resolve())/'stock'/'registered'
        output = directory/'fresh-stock.pixels'
        _, lines = run_child([stock, 'decode', data, '0', '0', str(args.frames), '-1'], output,
                             directory/'fresh-stock.check.log')
        held_records(lines, args.frames)
        if not filecmp.cmp(first, output, shallow=False):
            raise ValueError('Original registered products differ from the independently rebuilt stock decoder')
    return rows, first


def sample(args, directory, dispatch, data, arm, program):
    out = directory/'sample.out' if args.receiver == 'dsp' else Path(os.devnull)
    usage, lines = run_child(command(args, program, dispatch, data, 'clock'), out, directory/'sample.log')
    if args.receiver == 'dsp':
        count, repeats, wall, cpu, checksum = map(int, out.read_text().split())
        if (count, repeats) != (struct.unpack_from('<I', data.read_bytes(), 4)[0], 128):
            raise ValueError('The VP6DSP timed region changed its number of calls')
        return {**usage, 'operation_ns': wall, 'operation_cpu_ns': cpu, 'blocks': count*repeats, 'checksum': checksum}
    closes = held_records(lines, args.frames)
    marked = [re.fullmatch(r'VP6_BENCH repeats=(\d+) elapsed_ns=(\d+)', s) for s in lines if s.startswith('VP6_BENCH ')]
    if len(closes) != 2 or len(marked) != 1 or not marked[0] or int(marked[0].group(1)) != 2:
        raise ValueError(f'{arm} did not complete both original timed decodes')
    return {**usage, 'operation_ns': int(marked[0].group(2)), 'frames': 2*args.frames}


def clock(args, directory, dispatch, data, programs, metadata):
    order = list(programs)
    random.Random(args.seed).shuffle(order)
    first = {arm: sample(args, directory, dispatch, data, arm, programs[arm]) for arm in order}
    groups = []
    accepted = 0
    while accepted < args.rounds:
        offset = (accepted//2) % len(order)
        rotate = order[offset:] + order[:offset]
        if accepted % 2:
            rotate.reverse()
        before = ticks(metadata['siblings'])
        rows = {arm: sample(args, directory, dispatch, data, arm, programs[arm]) for arm in rotate}
        sibling = activity(before, ticks(metadata['siblings']))
        admitted = idle_enough(sibling, .90)
        groups.append({'order': rotate, 'samples': rows, 'siblings': sibling, 'accepted': admitted})
        accepted += int(admitted)
    return {'seed': args.seed, 'first': first, 'groups': groups}


def pc_region(path, program, symbol):
    entries = []
    for line in subprocess.check_output(['nm', '-n', program], text=True).splitlines():
        parts = line.split()
        if len(parts) == 3 and re.fullmatch('[0-9a-fA-F]+', parts[0]):
            entries.append((int(parts[0], 16), parts[2]))
    start = next(address for address, name in entries if name == symbol)
    end = next(address for address, _ in entries if address > start)
    obj = previous = None
    calls = own = inclusive = 0
    with path.open() as lines:
        for line in lines:
            line = line.rstrip()
            if line.startswith('ob='):
                obj = line[3:]
            parts = line.split()
            if obj == str(program) and len(parts) >= 3 and parts[0].startswith('0x'):
                address = int(parts[0], 16)
                if start <= address < end:
                    cost = int(parts[-1])
                    inclusive += cost
                    if not previous.startswith('calls='):
                        own += cost
                        if address == start:
                            calls += cost
            previous = line
    return {'calls': calls, 'inclusive_ir': inclusive, 'self_ir': own,
            'elf_start': start, 'elf_end': end}


def profile(args, directory, dispatch, data, programs, reference):
    rows = {}
    for arm, program in programs.items():
        raw = directory/(arm+'.callgrind')
        cmd = ['valgrind', '--tool=callgrind', '--compress-strings=no', '--cache-sim=no',
               '--branch-sim=no', '--callgrind-out-file='+str(raw)]
        if args.receiver == 'dsp':
            cmd += ['--collect-atstart=no', '--toggle-collect=run_blocks']
        else:
            cmd += ['--dump-instr=yes', '--compress-pos=no']
        output = directory/'profile.out'
        _, lines = run_child(command(args, program, dispatch, data, 'profile', cmd), output,
                             directory/(arm+'.profile.log'))
        if args.receiver == 'original':
            held_records(lines, args.frames)
            if not filecmp.cmp(reference, output, shallow=False):
                raise ValueError(f'{arm} changes pixels under Callgrind')
        values = functions(raw, program)
        symbol = 'vp6_filter_diag4_c' if dispatch == 'scalar' else 'ff_vp6_filter_diag4_sse2'
        observed = pc_region(raw, program, symbol) if args.receiver == 'original' else values['functions'].get(symbol)
        if not observed or not observed['calls']:
            raise ValueError(f'{arm} did not exercise the expected {dispatch} callback {symbol}')
        if args.receiver == 'dsp' and observed['calls'] != 4*struct.unpack_from('<I', data.read_bytes(), 4)[0]:
            raise ValueError(f'{arm} changed the marked diagonal callback count')
        if args.expected_calls and args.receiver == 'original':
            film = directory.name.split('-', 2)[2]
            expected = json.loads(args.expected_calls.read_text())['films'][film]['calls']
            if observed['calls'] != expected:
                raise ValueError(f'{arm} executed {observed["calls"]} callbacks, expected {expected} from the registered trace')
        rows[arm] = {'registered_callback': symbol, 'callback': observed, 'guest_ir': values['guest_ir'],
                     'named_functions': values['functions']}
        (directory/(arm+'.callgrind.gz')).write_bytes(gzip.compress(raw.read_bytes(), mtime=0))
        raw.unlink()
    return rows


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('receiver', choices=('dsp', 'original'))
    p.add_argument('mode', choices=('clock', 'instructions'))
    p.add_argument('--cache', type=Path, default=HERE.parents[5]/'.research-cache/ffmpeg')
    p.add_argument('--original', type=Path, help='restored archive with clock/ and tapes/')
    p.add_argument('--input', action='append', default=[], metavar='FILM=PACKET_TAPE',
                   help='rebuild the original clients on public source products and decode these tapes')
    p.add_argument('--frames', type=int, default=12)
    p.add_argument('--all-profiles', action='store_true',
                   help='profile all three original decoder films, both dispatch modes and every product')
    p.add_argument('--expected-calls', type=Path, help='capture.json from the same frame prefixes')
    p.add_argument('--cpu', type=int, required=True)
    p.add_argument('--rounds', type=int, default=8)
    p.add_argument('--seed', type=int, default=17)
    p.add_argument('--artifacts', type=Path, required=True)
    a = p.parse_args()
    if a.receiver == 'original' and a.original is None and not a.input:
        p.error('Supply --original for the retained products or --input FILM=PACKET_TAPE for public reissues')
    out = a.artifacts.resolve()
    out.mkdir(parents=True, exist_ok=True)
    metadata = host(a.cpu, 'clang-18')
    os.sched_setaffinity(0, {a.cpu})
    result = {'host': metadata, 'receiver': a.receiver, 'mode': a.mode, 'cases': {}}
    for name, dispatch, data, programs in subjects(a):
        folder = out/name
        folder.mkdir(exist_ok=True)
        qualification, reference = qualify(a, folder, dispatch, data, programs)
        observed = clock(a, folder, dispatch, data, programs, metadata) if a.mode == 'clock' else profile(a, folder, dispatch, data, programs, reference)
        result['cases'][name] = {'qualification': qualification, a.mode: observed}
        print(name, a.mode, 'qualified', flush=True)
    (out/'report.json').write_text(json.dumps(result, indent=2)+'\n')


if __name__ == '__main__':
    main()
