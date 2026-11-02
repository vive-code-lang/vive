#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Time complete registered VP6 decodes or observe guest instructions on the same packet tapes."""
import argparse
import filecmp
import gzip
import json
import os
from pathlib import Path
import random
import re
import subprocess
import sys
import tempfile
import time
import zlib

FFMPEG = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(FFMPEG / 'video'))
from host import activity, host, idle_enough, ticks


def paths(values):
    return {name: Path(path).resolve() for name, path in (v.split('=', 1) for v in values)}


def run_child(command, output, diagnostic):
    with open(output, 'wb') as pixels, diagnostic.open('wb') as log:
        start = time.monotonic_ns()
        proc = subprocess.Popen(command, stdout=pixels, stderr=log)
        _, status, usage = os.wait4(proc.pid, 0)
        elapsed = time.monotonic_ns() - start
        proc.returncode = os.waitstatus_to_exitcode(status)
    lines = diagnostic.read_text().splitlines()
    if proc.returncode:
        raise ValueError(f'{command[0]} exited {proc.returncode}: {lines[-3:]}')
    return {'wall_ns': elapsed, 'user_ns': round(usage.ru_utime * 1e9),
            'system_ns': round(usage.ru_stime * 1e9),
            'minor_faults': usage.ru_minflt, 'major_faults': usage.ru_majflt,
            'voluntary_switches': usage.ru_nvcsw, 'involuntary_switches': usage.ru_nivcsw}, lines


def held_records(lines, frames):
    entries = [line for line in lines if line.startswith('CLOSE ')]
    expected = f'CLOSE packets={frames} frames={frames} errors=0 terminal=0 '
    if not entries or any(not e.startswith(expected) or not e.endswith('changed=0') for e in entries):
        raise ValueError('VP6 returned an incomplete decode or changed a retained packet or frame')
    return entries


def qualify(programs, tape, frames, directory):
    checks = {}
    original = directory / 'reference.pixels'
    diagnostic = directory / 'client.log'
    expected_close = None
    for arm, program in programs.items():
        output = original if expected_close is None else directory / 'trial.pixels'
        _, lines = run_child([program, 'decode', tape, '0', '0', str(frames), '-1'], output, diagnostic)
        close, = held_records(lines, frames)
        if expected_close is None:
            expected_close = close
        elif close != expected_close or not filecmp.cmp(original, output, shallow=False):
            raise ValueError(f'{arm} differs from the first decoder for {tape.name}')
        checks[arm] = {'active_bytes': output.stat().st_size, 'crc32': f'{zlib.crc32(output.read_bytes()):08x}',
                       'closed': close}
    return checks, original


def clock(programs, tape, frames, directory, metadata, seed, rounds):
    order = list(programs)
    random.Random(seed).shuffle(order)
    diagnostic = directory / 'client.log'

    def sample(arm, repeats):
        command = [programs[arm], 'bench', tape, '0', '0', str(frames), '-1', str(repeats)]
        result, lines = run_child(command, os.devnull, diagnostic)
        if len(held_records(lines, frames)) != repeats:
            raise ValueError('VP6 did not complete every repeat')
        line, = [s for s in lines if s.startswith('VP6_BENCH ')]
        result['operation_ns'] = int(line.split('elapsed_ns=')[1])
        result['per_decode_ns'] = result['operation_ns'] / repeats
        return result

    calibration = {arm: sample(arm, 1) for arm in order}
    fastest = min(s['operation_ns'] for s in calibration.values())
    repeats = max(1, (50_000_000 + fastest - 1) // fastest)
    groups = []
    admitted = 0
    while admitted < rounds:
        offset = (admitted // 2) % len(order)
        rotation = order[offset:] + order[:offset]
        if admitted % 2:
            rotation.reverse()
        before = ticks(metadata['siblings'])
        samples = {arm: sample(arm, repeats) for arm in rotation}
        sibling = activity(before, ticks(metadata['siblings']))
        accepted = idle_enough(sibling, .90)
        groups.append({'order': rotation, 'samples': samples, 'siblings': sibling, 'accepted': accepted})
        if accepted:
            admitted += 1
    return {'seed': seed, 'repeats': repeats, 'calibration': calibration, 'groups': groups}


def functions(path, program=None):
    """Aggregate uncompressed Callgrind Ir and call edges for named decoder functions."""
    symbols = {}
    if program is not None:
        for row in subprocess.check_output(['nm', '-n', program], text=True).splitlines():
            parts = row.split()
            if len(parts) == 3 and parts[1] in ('t', 'T') and re.search(r'vp(?:5|6)|vpx_rac|^ff_huff_build_tree$', parts[2]):
                symbols[int(parts[0], 16)] = parts[2]
    def resolve(name):
        if re.fullmatch(r'0x[0-9a-fA-F]+', name):
            return symbols.get(int(name, 16), name)
        return name
    values = {}
    name = callee = None
    pending = None
    total = None
    lines = gzip.decompress(path.read_bytes()).decode().splitlines() if path.suffix == '.gz' else path.read_text().splitlines()
    for line in lines:
        if line.startswith('summary:'):
            total = int(line.split()[1])
        elif line.startswith('fn='):
            name = resolve(line[3:])
            callee = pending = None
        elif line.startswith('cfn='):
            callee = resolve(line[4:])
        elif line.startswith('calls='):
            pending = int(line[6:].split()[0])
        elif re.match(r'^[-+*0-9]', line):
            cost = int(line.split()[1])
            if pending is not None:
                if re.search(r'vp(?:5|6)|vpx_rac|^ff_huff_build_tree$', callee or ''):
                    row = values.setdefault(callee, [0, 0, 0])
                    row[0] += pending
                    row[1] += cost
                pending = None
            elif re.search(r'vp(?:5|6)|vpx_rac|^ff_huff_build_tree$', name or ''):
                values.setdefault(name, [0, 0, 0])[2] += cost
    if not total or not values:
        raise ValueError('Callgrind did not record the VP6 decode')
    return {'guest_ir': total, 'functions': {k: dict(calls=v[0], inclusive_ir=v[1], self_ir=v[2])
                                             for k, v in sorted(values.items())}}


def profile(programs, tape, frames, directory, reference, profiles):
    rows = {}
    for arm, program in programs.items():
        data = directory / (arm + '.callgrind')
        output = directory / 'profile.pixels'
        command = ['valgrind', '--tool=callgrind', '--compress-strings=no', '--compress-pos=no',
                   '--cache-sim=no', '--branch-sim=no', '--callgrind-out-file=' + str(data),
                   '--log-file=' + str(directory / 'valgrind.log'),
                   program, 'decode', tape, '0', '0', str(frames), '-1']
        _, lines = run_child(command, output, directory / 'client.log')
        held_records(lines, frames)
        if not filecmp.cmp(reference, output, shallow=False):
            raise ValueError('Instrumentation changed the decoded pixels')
        rows[arm] = functions(data, program)
        if profiles:
            profiles.mkdir(parents=True, exist_ok=True)
            (profiles/(arm+'.callgrind.gz')).write_bytes(gzip.compress(data.read_bytes(), mtime=0))
    return rows


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('mode', choices=('clock', 'instructions'))
    p.add_argument('--program', action='append', required=True, metavar='ARM=REGISTERED_CLIENT')
    p.add_argument('--input', action='append', required=True, metavar='NAME=PACKET_TAPE')
    p.add_argument('--profiles', type=Path, help='retain raw Callgrind records outside the clock')
    p.add_argument('--frames', type=int, default=36)
    p.add_argument('--cpu', type=int, required=True)
    p.add_argument('--rounds', type=int, default=8)
    p.add_argument('--seed', type=int, action='append')
    p.add_argument('--artifacts', type=Path, required=True)
    a = p.parse_args()
    programs, tapes = paths(a.program), paths(a.input)
    a.artifacts.mkdir(parents=True, exist_ok=True)
    metadata = host(a.cpu, 'clang-18')
    os.sched_setaffinity(0, {a.cpu})
    result = {'host': metadata, 'mode': a.mode, 'frames': a.frames,
              'programs': {k: str(v) for k, v in programs.items()}, 'films': {}}
    for label, tape in tapes.items():
        with tempfile.TemporaryDirectory(prefix='vp6-qualification-') as temp:
            folder = Path(temp)
            qualification, reference = qualify(programs, tape, a.frames, folder)
            cell = {'qualification': qualification}
            if a.mode == 'clock':
                cell['cohorts'] = [clock(programs, tape, a.frames, folder, metadata, seed, a.rounds)
                                   for seed in (a.seed or [8911, 31891])]
            else:
                cell['instructions'] = profile(programs, tape, a.frames, folder, reference, a.profiles/label if a.profiles else None)
            result['films'][label] = cell
        print(label, a.mode, 'qualified', flush=True)
    (a.artifacts / 'report.json').write_text(json.dumps(result, indent=2) + '\n')


if __name__ == '__main__':
    main()
