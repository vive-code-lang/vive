"""Compare raw parser callbacks and public AVParser histories, including packet bytes."""
import argparse
from dataclasses import dataclass
import filecmp
import json
from pathlib import Path
import random
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from upstream.avclient import client_link


@dataclass
class Fragment:
    data: bytes
    complete: bool = False


def build(root, target):
    cmd = client_link(root)
    i = cmd.index('ffprobe_g')
    cmd[i:i+1] = [str(target), '-std=c11', '-I', str(root), '-I', str((root/'src').resolve()),
                  str(HERE/'audio_parser.c')]
    subprocess.run(cmd, cwd=root, check=True)


def chunks(raw, stride):
    return [Fragment(raw[i:i + stride]) for i in range(0, len(raw), stride)]


def histories(stock, path, codec):
    raw = path.read_bytes()
    probe = subprocess.check_output([stock/'ffprobe', '-v', 'error', '-f', codec, '-show_packets', '-show_entries',
                                    'packet=pos,size', '-of', 'json', path])
    packets = [raw[int(p['pos']):int(p['pos'])+int(p['size'])] for p in json.loads(probe)['packets']]
    assert len(packets) > 1
    short = b''.join(packets[:18])
    yield 'stream', chunks(b''.join(packets), 32749)
    for stride in (1, 2, 7, 8, 27, 39, 61, 257, 4096):
        yield f'chunks-{stride}', chunks(short[:24000], stride)
    yield 'complete', [Fragment(p, True) for p in packets[:100]]
    yield 'toggle-mode', [Fragment(p, not(i & 3)) for i, p in enumerate(packets[:40])]
    yield 'drain-restart', [*chunks(short[:1047], 37), Fragment(b''), None, *chunks(short, 555)]
    if codec == 'tak':
        marker = b'\xff\xa0'
    else:
        marker = bytes.fromhex('f8726fba' if codec == 'truehd' else 'f8726fbb')
    rng = random.Random(720)
    garbage = rng.randbytes(507)
    for prefix in (0, 1, 3, 7, 8, 21):
        bad = (garbage[:prefix] + marker + garbage) * 3
        yield f'resynchronize-{prefix}', chunks(bad + short + bad, 47)
    damaged = []
    for i, packet in enumerate(packets[:60]):
        p = bytearray(packet)
        if i % 3 == 0:
            p[i % len(p)] ^= 128
        elif i % 3 == 1:
            del p[max(1, len(p) // 3):]
        damaged.append(bytes(p))
    yield 'malformed-packets', [Fragment(p, True) for p in damaged]
    yield 'malformed-stream', chunks(b''.join(damaged) + short, 113)
    yield 'short-and-empty', [Fragment(b'', True), *(Fragment(garbage[:n], True) for n in range(1, 65))]
    yield 'sync-boundaries', [Fragment(bytes(2) + marker[:n]) for n in range(len(marker)+1)] + chunks(short, 31)


def compare(clients, out, name, codec, records, direct):
    src = out/'fragments.bin'
    with src.open('wb') as f:
        for item in [*records, Fragment(b''), Fragment(b'')]:
            if item is None:
                f.write(b'\xff' * 4)
            else:
                f.write(struct.pack('>I', len(item.data) | int(item.complete) << 31))
                f.write(item.data)
    for idx, runner in enumerate(clients):
        with (out/f'{idx}.trace').open('wb') as trace, (out/f'{idx}.log').open('wb') as log:
            subprocess.run([runner, codec, str(direct), src, out/f'{idx}.packets'], stdout=trace, stderr=log, check=True)
    for kind in ('trace', 'log', 'packets'):
        if not filecmp.cmp(out/f'0.{kind}', out/f'1.{kind}', shallow=False):
            raise AssertionError((name, codec, direct, kind, out))
    lines = (out/'0.trace').read_text().splitlines()
    return {'history': name, 'codec': codec, 'direct': direct,
            'calls': sum(line != 'reset' for line in lines), 'packet_bytes': (out/'0.packets').stat().st_size}


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    for key in ['stock', 'checked', 'out', 'samples']:
        cli.add_argument('--'+key, type=Path, required=True)
    cli.add_argument('--codec', choices=('mlp','truehd','tak'), action='append')
    a = cli.parse_args()
    out = a.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    clients = []
    for name, build_tree in [('stock',a.stock),('checked',a.checked)]:
        exe = out / (name + '-client')
        build(build_tree.resolve(), exe)
        clients.append(exe)
    inputs = {'tak': ['lossless-audio/luckynight-partial.tak'],
              'mlp': ['lossless-audio/luckynight-partial.mlp'],
              'truehd': ['lossless-audio/truehd_5.1.raw','truehd/atmos.thd','truehd/ticket-1726-monocut.thd','truehd/spdifenc-branch-padding.thd']}
    result = []
    for codec in a.codec or inputs:
        for path in inputs[codec]:
            for name, records in histories(a.stock.resolve(), a.samples/path, codec):
                for direct in (0,1):
                    result.append(compare(clients, out, path+' '+name, codec, records, direct))
            print(path, len(result), flush=True)
    (out/'results.json').write_text(json.dumps(result, indent=2)+'\n')
    print(len(result), 'histories,', sum(r['calls'] for r in result), 'parser calls per build')
