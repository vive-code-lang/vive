"""Compare AVIO bytes, statuses, parameter-set counts and traces at the container ABI."""
import re
import struct
import subprocess


def compare_calls(stock, vive, harness, client, cases):
    controls = list(cases)
    inputs = b''.join(struct.pack('>IB', len(data), mode) + data for data, mode in controls)
    runs = []
    for build in (stock, vive):
        subprocess.run(['make','-f','Makefile','-f',harness / 'client.mk',client], cwd=build, check=True)
        run = subprocess.run([build / client], input=inputs, capture_output=True, check=True)
        lines = re.sub(rb' @ 0x[\da-fA-F]+', b'', run.stderr).splitlines()
        runs.append((run.stdout, lines))
    offsets = [0, 0]
    for i, (source, mode) in enumerate(controls):
        pair = []
        for j, (binary, _) in enumerate(runs):
            pos = offsets[j]
            status, count, size = struct.unpack_from('>iiI', binary, pos)
            pair.append((status, count, binary[pos + 12:pos + 12 + size]))
            offsets[j] += 12 + size
        if pair[0] != pair[1]:
            raise ValueError(f'case {i}, mode {mode}, input {len(source)} bytes: '
                             f'{[(r, n, len(b), b[:32].hex()) for r,n,b in pair]}')
    if any(pos != len(run[0]) for pos,run in zip(offsets,runs)):
        raise ValueError('unconsumed client output')
    if runs[0][1] != runs[1][1]:
        for i, pair in enumerate(zip(runs[0][1],runs[1][1])):
            if pair[0] != pair[1]:
                raise ValueError(f'diagnostic {i}: {pair}')
        raise ValueError(f'diagnostic lengths: {[len(r[1]) for r in runs]}')
    print(f'{len(controls)} configuration and sample calls, {len(runs[0][1])} trace lines matched stock')

