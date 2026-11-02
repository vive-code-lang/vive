#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Observe marked 4XM FFCodec calls and regrade the original one-picture Callgrind dumps."""
import argparse
from bisect import bisect_right
from collections import Counter
import filecmp
import gzip
import json
import os
import platform
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2]))
sys.path.insert(0, str(HERE.parents[2]/'video'))
from host import host
from reservation_products import studies
from reservation_products.video.fourxm.driver import FILMS
from reservation_products.video.fourxm.observe import populations


def symbols(program):
    if program is None:
        return [], []
    debug = program.with_name(program.name+'_g')
    image = debug if debug.is_file() else program
    raw = subprocess.run(['nm', '-S', '-n', '--defined-only', image], capture_output=True, text=True, check=True)
    entries = []
    for line in raw.stdout.splitlines():
        fields = line.split(maxsplit=3)
        if len(fields) == 4 and fields[2] in ('t', 'T', 'w', 'W'):
            entries.append((int(fields[0], 16), int(fields[1], 16), fields[3]))
    return [start for start, size, name in entries], entries


def counters(path, program=None):
    opener = gzip.open if path.suffix == '.gz' else open
    with opener(path, 'rt', errors='replace') as stream:
        return parse_counters(path, stream.read().splitlines(), program)


def parse_counters(path, lines, program=None):
    ids = {}
    starts, entries = symbols(program)
    for line in lines:
        match = re.fullmatch(r'(?:c)?fn=\((\d+)\) (.+)', line)
        if match:
            name = match[2]
            if re.fullmatch(r'0x[0-9a-fA-F]+', name):
                addr = int(name, 16)
                index = bisect_right(starts, addr)-1
                if index >= 0 and addr < starts[index]+entries[index][1]:
                    name = entries[index][2]
            ids[match[1]] = name

    def name_of(label):
        match = re.match(r'\((\d+)\)', label)
        return ids.get(match[1], label) if match else label

    event_names = next(line.split()[1:] for line in lines if line.startswith('events:'))
    summary = next(line.split()[1:] for line in lines if line.startswith('summary:'))
    totals = dict(zip(event_names, map(int, summary)))
    positions = len(next(line.split()[1:] for line in lines if line.startswith('positions:')))
    ir = positions+event_names.index('Ir')
    self_cost, inclusive, calls = Counter(), Counter(), Counter()
    function = callee = None
    edge = False
    for line in lines:
        if line.startswith('fn='):
            function = name_of(line[3:])
        elif line.startswith('cfn='):
            callee = name_of(line[4:])
        elif line.startswith('calls='):
            calls[callee] += int(line.split()[0][6:])
            edge = True
        elif line.startswith(('jumps=', 'jcnd=')):
            callee = None
            edge = True
        elif line and line[0] in '*+-0123456789':
            fields = line.split()
            cost = int(fields[ir]) if len(fields) > ir else 0  # Callgrind omits trailing zero counters.
            if edge:
                if callee:
                    inclusive[callee] += cost
                edge = False
            else:
                self_cost[function] += cost
    if sum(self_cost.values()) != totals['Ir']:
        raise ValueError(f'{path} did not account for every guest instruction')
    roots = {}
    for name in sorted(n for n in (set(calls)|set(self_cost)) if n is not None):
        if 'fourxm' in name or name in ('idct', 'idct_c', 'decode_i_frame', 'decode_i2_frame', 'decode_p_frame'):
            roots[name] = {'calls': calls[name], 'self_Ir': self_cost[name], 'inclusive_Ir': inclusive[name]}
    return {'events': totals, 'roots': roots, 'largest_self_Ir': dict(self_cost.most_common(16))}


def execute(directory, command):
    directory.mkdir(parents=True, exist_ok=True)
    with (directory/'outcome.txt').open('wb') as output, (directory/'diagnostic.log').open('wb') as errors:
        subprocess.run(list(map(str, command)), cwd=directory, stdout=output, stderr=errors, check=True)
    return (directory/'outcome.txt').read_text().strip()


def compress(path):
    with path.open('rb') as data, gzip.open(path.with_suffix(path.suffix+'.gz'), 'wb') as saved:
        while chunk := data.read(1024*1024):
            saved.write(chunk)
    path.unlink()


def predictive(args, out):
    arms = ('stock','predict','guard','intra') if args.actors else tuple(studies()[args.family].manifest['arms'])
    cohorts = populations(args, out, ('stock','intra') if args.copies else arms, args.family)
    result = {}
    for origin, programs, movies, root in cohorts:
        if args.copies:
            programs = {'stock': programs['stock'], 'prior': programs['intra'],
                        **{name: args.copies/'origins'/origin/name for name in ('pairs','rows','words')}}
        for name in args.film:
            movie = movies['version2' if name == 'ifr2' else name]
            packets, frames, size, fmt, bad = FILMS[name]
            for arm, directory in programs.items():
                work = out/origin/arm/name
                program = directory/'resident'
                cmd = [program, movie, 'ifr2' if name == 'ifr2' else 'all', 1, root/(name+'.raw'), 'guest', bad]
                options = ['valgrind', '--tool=callgrind', '--collect-atstart=no', '--branch-sim=yes',
                           '--dump-instr=yes', '--collect-jumps=yes', '--callgrind-out-file=counts',
                           '--log-file=valgrind.log']
                fields = execute(work, options+cmd).split()
                values = {key: int(value) for key, value in zip(fields[::2], fields[1::2])}
                found = tuple(values[k] for k in ('packets','frames','pixel_bytes','rejected'))
                if found != (packets, frames, size, int(bad >= 0)):
                    raise ValueError(f'{origin}/{arm}/{name} changed packet, frame, pixel or refusal counts')
                cell = counters(work/'counts', program)
                cell.update(packets=packets, frames=frames, pixel_bytes=size, rejected=found[-1])
                result['/'.join((origin,arm,name))] = cell
                compress(work/'counts')
    return result


def classic(args, out):
    arms = ('stock','rgb','row','before','after')
    result = {}
    for origin, programs, movies, gold in populations(args, out, arms):
        for name in args.film:
            modes = ('colour',) if name == 'version2' else ('colour','gray')
            for mode in modes:
                reference = out/origin/'stock'/mode/name/'native'
                for arm, directory in programs.items():
                    work = out/origin/arm/mode/name
                    command = [directory/'classic', movies[name], mode]
                    native = execute(work/'native', command)
                    options = ['valgrind','--tool=callgrind','--vgdb=no','--instr-atstart=no','--collect-atstart=yes',
                               '--branch-sim=yes','--callgrind-out-file=counts','--log-file=valgrind.log']
                    guest = execute(work/'callgrind', options+command)
                    if native.split(' cpu-flags ')[0] != guest.split(' cpu-flags ')[0]:
                        raise ValueError(f'{arm}/{name}/{mode} changed the registered picture or packet')
                    for filename in ('first-after.raw','current-after.raw','packet-after.bin'):
                        for run in ('native','callgrind'):
                            if not filecmp.cmp(reference/filename, work/run/filename, shallow=False):
                                raise ValueError(f'{arm}/{name}/{mode}/{run} changed {filename} after teardown')
                    marked = [p for p in (work/'callgrind').glob('counts*')
                              if b'fourxm-resident-picture' in p.read_bytes()[:8192]]
                    if len(marked) != 1:
                        raise ValueError('The classic receiver must dump exactly one marked picture')
                    cell = counters(marked[0], directory/'classic')
                    macroblocks = 0 if name == 'version2' else 1200
                    expected = {'vive_fourxm_rgb_block': macroblocks if arm != 'stock' else 0,
                                'vive_fourxm_classic_idct': macroblocks if arm in ('before','after') else 0}
                    if any(cell['roots'].get(root, {}).get('calls', 0) != count for root, count in expected.items()):
                        raise ValueError(f'{arm}/{name}/{mode} changed the registered macroblock dispatch')
                    cell.update(preflight=native, guest=guest, retained_picture_bytes=(reference/'current-after.raw').stat().st_size,
                                retained_packet_bytes=(reference/'packet-after.bin').stat().st_size)
                    result['/'.join((origin,arm,mode,name))] = cell
                    for path in (work/'callgrind').glob('counts*'):
                        compress(path)
    return result


def retained(args):
    if not args.retained:
        with gzip.open(HERE/'original-classic-counts.jsonl.gz', 'rt') as stream:
            return {name: parse_counters(name, dump.splitlines()) for name, dump in map(json.loads, stream)}
    result = {}
    for tree in args.retained:
        for path in sorted(tree.rglob('counts*')):
            if not path.is_file():
                continue
            opener = gzip.open if path.suffix == '.gz' else open
            with opener(path, 'rb') as stream:
                header = stream.read(8192)
            if b'fourxm-resident-picture' in header:
                result[tree.parent.name+'/'+str(path.relative_to(tree))] = counters(path)
    if not result:
        raise ValueError('The selected source groups contain no original marked 4XM picture dumps')
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('receiver', choices=('predictive','classic','retained'))
    parser.add_argument('--cache', type=Path, default=HERE.parents[5]/'.research-cache/ffmpeg')
    parser.add_argument('--family', choices=('fourxm', 'fourxm-copy'), default='fourxm')
    parser.add_argument('--copies', type=Path, help='restored 3683f3e2 predictor policy field alongside --actors')
    parser.add_argument('--actors', type=Path, help='restored original R41 clock participants')
    parser.add_argument('--retained', type=Path, action='append', help='original classic RGB, row or IDCT field root')
    parser.add_argument('--input', action='append', default=[], metavar='FILM=PATH')
    parser.add_argument('--film', choices=FILMS, action='append')
    parser.add_argument('--cpu', type=int, help='Linux CPU for a live registered instruction profile')
    parser.add_argument('--artifacts', type=Path, required=True)
    args = parser.parse_args()
    if args.copies and (args.receiver != 'predictive' or args.family != 'fourxm-copy' or not args.actors):
        parser.error('--copies requires predictive --family fourxm-copy and the original --actors')
    if args.actors and args.family == 'fourxm-copy' and not args.copies:
        parser.error('The original copy policies require --copies FIELD_ROOT')
    if args.receiver == 'classic' and (args.actors or 'ifr2' in (args.film or [])):
        parser.error('The one-picture receiver uses the public classic products and the three full-film inputs')
    if args.receiver != 'retained' and args.cpu is None:
        parser.error('A live registered instruction profile requires --cpu')
    args.film = args.film or (list(FILMS) if args.receiver == 'predictive' else ['version1','dracula','version2'])
    out = args.artifacts.resolve()
    out.mkdir(parents=True, exist_ok=True)
    if args.receiver == 'retained':
        cells = retained(args)
        metadata = {'reader_system': platform.system(), 'reader_machine': platform.machine()}
    else:
        os.sched_setaffinity(0, {args.cpu})
        cells = predictive(args, out) if args.receiver == 'predictive' else classic(args, out)
        metadata = host(args.cpu,'clang-18')
    report = {'host': metadata, 'receiver': args.receiver,
              'source': 'original SDKs' if args.actors else 'original dumps' if args.receiver == 'retained' else 'public source products',
              'cells': cells}
    (out/'report.json').write_text(json.dumps(report, indent=2)+'\n')
    print(len(cells), '4XM instruction observations')


if __name__ == '__main__':
    main()
