"""Observe real allocator and copy calls strictly between the ring clock markers."""
import json
import os
from pathlib import Path
import subprocess


def observe(exe, operation, calls, expected):
    symbol = next(row.split()[0] for row in subprocess.check_output(
        ['nm', '-n', exe], text=True).splitlines() if row.endswith(' T ring_start'))
    got = {}
    for line in subprocess.check_output(['objdump', '-R', exe], text=True).splitlines():
        fields = line.split()
        if len(fields) == 3 and fields[2].split('@')[0] in ('memcpy', 'memmove'):
            got[fields[2].split('@')[0]] = int(fields[0], 16)
    command = ['gdb', '--quiet', '--batch', '--nx', '--nh', '-x', Path(__file__).with_name('region_allocations.gdb'),
               '--args', exe, '65536', str(operation), str(calls)]
    env = dict(os.environ, RING_SYMBOL=symbol, RING_GOT=json.dumps(got), RING_CALLS=str(calls))
    result = subprocess.run(command, text=True, capture_output=True, env=env, check=True)
    if 'exited normally' not in result.stdout:
        raise ValueError((exe, result.stdout, result.stderr))
    output, = [r for r in result.stdout.splitlines() if r and all(x.isdecimal() for x in r.split())]
    if int(output.split()[0]) != expected * calls % 2**64:
        raise ValueError((exe, output))
    record, = [r for r in result.stdout.splitlines() if r.startswith('RESERVE_REGIONS ')]
    regions = json.loads(record.split(' ', 1)[1])
    if len(regions) != calls:
        raise ValueError((exe, len(regions), calls))
    return dict(program=str(exe), operation=operation, calls=calls, output=output, regions=regions)
