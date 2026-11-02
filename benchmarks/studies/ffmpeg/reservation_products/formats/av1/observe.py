# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Compare full AV1 outputs and report the original C clients’ inner clocks."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

from media import FILMS

actor, media = map(Path, sys.argv[1:3])
kind, form, repeats, mode = sys.argv[3:]
out = sys.stdout.buffer
repeats = int(repeats)
timer = {}
packet_cases = ('metadata-only', 'frame-initial', 'delimiter-interior', 'empty-only', 'redundant-mixed',
                'invalid-length-interior', 'extension-interior', 'no-length-only', 'padding-invalid-tail')


def invoke(program, *args):
    return subprocess.check_output([actor / program, *map(str, args)])


def numbers(program, *args):
    return tuple(map(int, invoke(program, *args).split()))


if kind == 'probe':
    card = media / (form + '.card')
    if mode == 'qualify':
        scores = invoke('probe', card, 1)
        if list(map(int, scores.split())) != [51] * len(FILMS):
            raise ValueError('registered probe score changed')
        out.write(scores)
    else:
        wall, cpu, score = numbers('probe', card, repeats)
        timer = dict(operation_ns=wall, process_cpu_ns=cpu, probes=repeats * len(FILMS), score=score)
elif kind == 'annex':
    films = [media / (film + '-' + shape + '.bin') for film in FILMS for shape in ('annex-sized', 'annex-implicit')]
    if mode == 'qualify':
        out.write(invoke('annex-wire', 1, form, *films))
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp) / 'manifest'
            path.write_text('r210 r210-source-annex-sized.bin 0 ' + form + ' 32768 -1 0 0 20\n')
            out.write(invoke('annex-packets', path, media))
    else:
        wall, cpu, packets, payload = numbers('annex-clock', repeats, form, *films)
        if packets != 320 * repeats:
            raise ValueError('Annex B packet count changed')
        timer = dict(operation_ns=wall, process_cpu_ns=cpu, packets=packets, packet_bytes=payload)
elif kind == 'raw':
    chunk, seek = (32768, 1) if form == 'file' else (997, 0)
    elapsed = cpu = packets = total = 0
    with tempfile.TemporaryDirectory() as temp:
        wire = Path(temp) / 'packets.bin'
        for film in FILMS:
            rc, count, size, digest, wall, process = numbers('raw-packets', media / (film + '-obu.bin'),
                chunk, seek, 1 if mode == 'qualify' else repeats, wire if mode == 'qualify' else '-')
            if rc != -541478725:
                raise ValueError('raw OBU reader did not end at AVERROR_EOF')
            elapsed += wall
            cpu += process
            packets += count
            total += size
            if mode == 'qualify':
                out.write(wire.read_bytes())
                out.write(f'{rc} {count} {size} {digest}\n'.encode())
    if packets != 160 * (1 if mode == 'qualify' else repeats):
        raise ValueError('raw OBU packet count changed')
    timer = dict(operation_ns=elapsed, process_cpu_ns=cpu, packets=packets, packet_bytes=total)
else:
    if mode == 'qualify':
        all_cards = sorted((media / form).glob('*.obu'))
        if kind == 'sequence':
            for card in all_cards:
                out.write(invoke('sequence-fields', card))
        else:
            out.write(invoke('sequence-packets', *all_cards))
    else:
        if kind == 'sequence':
            sizes = (11, 11, 11, 29, 11, 30)
            cases = [media / form / f'{film}-{length}-alone.obu' for film, length in zip(FILMS, sizes)]
            cases += [media / form / 'fixed-05.obu', media / form / 'fixed-06.obu']
        else:
            cases = [media / form / (name + '.obu') for name in packet_cases]
        wall, calls, checksum = numbers('sequence-clock', 'sequence' if kind == 'sequence' else 'packet', repeats, *cases)
        timer = dict(operation_ns=wall, calls=calls, checksum=checksum)
if mode == 'clock':
    print(json.dumps(timer))
