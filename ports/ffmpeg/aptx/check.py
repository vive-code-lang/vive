"""Compare both original demuxers, including a packet kept past AVFormat close."""
import argparse
import json
import os
import re
import selectors
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from upstream.avclient import client_link

def packet_client(build, out):
    out.mkdir(parents=True, exist_ok=True)
    command = client_link(build)
    command[command.index('ffprobe_g')] = str(out / 'packet_client')
    command[1:1] = [str(HERE / 'packet_client.c'), '-I' + str(build), '-I' + str(build / 'src'),
                    '-Wl,--wrap=avformat_new_stream', '-Wl,--wrap=av_grow_packet']
    subprocess.run(command, cwd=build, check=True)
    return out

def held_packet(program, kind, frame):
    command = [program / 'packet_client', kind, 'pipe:0', '44100', '0', '0', '-1', '1']
    with subprocess.Popen(command, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE) as p:
        p.stdin.write(frame)
        p.stdin.flush()
        with selectors.DefaultSelector() as selector:
            selector.register(p.stdout, selectors.EVENT_READ)
            first = os.read(p.stdout.fileno(), len(frame)) if selector.select(8) else b''
        rest, log = p.communicate(timeout=20)
    assert p.returncode == 0 and first == frame and rest == frame
    assert f'held after close {len(frame)} 1 0'.encode() in log
    return first + rest, log

def run(args, data=None):
    p = subprocess.run(args, input=data, capture_output=True, timeout=45)
    err = re.sub(rb'@ 0x[0-9a-fA-F]+', b'@ context', p.stderr)
    return p.returncode, p.stdout, err

def compare(products, directory, tool, args, data=None):
    directory.mkdir(parents=True, exist_ok=True)
    values = []
    for arm, product in products.items():
        command = [product / tool, *args]
        result = run(command, data)
        (directory / (arm + '.args')).write_text(json.dumps(list(map(str, command))) + '\n')
        (directory / (arm + '.status')).write_text(str(result[0]) + '\n')
        (directory / (arm + '.out')).write_bytes(result[1])
        (directory / (arm + '.err')).write_bytes(result[2])
        values.append(result)
    if values[0] != values[1]:
        raise AssertionError(f'different original output in {directory}')
    return values[0]

def check(products, samples, work):
    wav = samples / 'audio-reference/luckynight_2ch_44kHz_s16.wav'
    work.mkdir(parents=True, exist_ok=True)
    clients = {arm: packet_client(build, work / 'clients' / arm) for arm, build in products.items()}
    fates = {}
    for arm, build in products.items():
        subprocess.run(['make', '-j1', 'SAMPLES=' + str(samples), 'fate-aptx', 'fate-aptx-hd'],
                       cwd=build, check=True)
        fates[arm] = {name: (build / 'tests/data/fate' / (name + '.rep')).read_text().strip()
                      for name in ('aptx', 'aptx-hd')}
        assert all(report.split(':', 2)[1] == '0' for report in fates[arm].values())
    rows = []
    held = {}
    for kind, extension, block in [('aptx', 'aptx', 4), ('aptx_hd', 'aptxhd', 6)]:
        step = 256 * block
        directory = work / kind
        for transport in ('file', 'pipe'):
            data = wav.read_bytes() if transport == 'pipe' else None
            args = ['-nostdin', '-v', 'error', '-f', 'wav', '-i', 'pipe:0' if data else wav,
                    '-map', '0:a:0', '-af', 'aresample', '-c:a', kind, '-f', kind, 'pipe:1']
            status, wire, _ = compare(products, directory / ('encode-' + transport), 'ffmpeg', args, data)
            assert status == 0 and len(wire) > 3 * step
            if transport == 'file':
                complete = wire
            else:
                assert wire == complete
        specimens = {'full': complete, 'empty': b'', 'one': complete[:1],
                     'subblock': complete[:block-1], 'block': complete[:block],
                     'block-plus': complete[:block+1], 'almost-packet': complete[:step-1],
                     'packet': complete[:step], 'short-aligned': complete[:2*step+block],
                     'short-corrupt': complete[:2*step+block+1]}
        for name, wire in specimens.items():
            medium = directory / (name + '.' + extension)
            medium.write_bytes(wire)
            for transport in ('file', 'pipe'):
                data = wire if transport == 'pipe' else None
                target = 'pipe:0' if data is not None else medium
                case = directory / (name + '-' + transport)
                select = ['-v', 'warning', '-f', kind, '-sample_rate', '44100', '-i', target]
                probe = ['-show_packets', '-show_streams', '-show_data', '-of', 'json']
                code, raw, _ = compare(products, case / 'probe', 'ffprobe', [*select, *probe], data)
                rows_in = json.loads(raw).get('packets', []) if raw.strip() else []
                assert code == 0 and sum(int(p['size']) for p in rows_in) == len(wire)
                assert sum('C' in p['flags'] for p in rows_in) == bool(len(wire) % block)
                code, decoded, _ = compare(products, case / 'decode', 'ffmpeg',
                                           ['-nostdin', *select, '-map', '0:a:0', '-f', 's32le', 'pipe:1'], data)
                if name == 'full':
                    assert code == 0 and decoded
                    for interval in ('0.1%+#3', '-0.1%+#2'):
                        compare(products, case / ('seek-' + interval), 'ffprobe',
                                [*select, '-read_intervals', interval, *probe], data)
                rows.append(dict(format=kind, medium=name, transport=transport,
                                 wire=len(wire), packets=len(rows_in), decoded=len(decoded), decode_status=code))
        medium = directory / ('short-aligned.' + extension)
        for rate in ('-', '8000', '0', '-1', '2147483648'):
            options = [] if rate == '-' else ['-sample_rate', rate]
            compare(products, directory / ('option-' + rate), 'ffprobe',
                    ['-v', 'warning', *options, '-i', medium, '-show_streams', '-of', 'json'])
        for name, src, faults in [
                ('aligned', 'short-aligned', (0, 0, -1)), ('corrupt', 'short-corrupt', (0, 0, -1)),
                ('stream-nomem', 'full', (1, 0, -1)), ('packet-nomem', 'full', (0, 1, -1)),
                ('second-nomem', 'full', (0, 2, -1)), ('read-eio', 'full', (0, 0, 0)),
                ('partial-eio', 'full', (0, 0, step + block + 1))]:
            path = directory / (src + '.' + extension)
            transports = ('file', 'pipe') if faults[-1] < 0 else ('avio',)
            for transport in transports:
                body = path.read_bytes() if transport == 'pipe' else None
                args = [kind, 'pipe:0' if body is not None else path, '44100', *map(str, faults), '8']
                code, _, trace = compare(clients, directory / (name + '-api-' + transport), 'packet_client', args, body)
                assert code == 0
                if name == 'stream-nomem':
                    assert b'open -12 context 0' in trace
                if name in ('packet-nomem', 'second-nomem'):
                    assert b'read -12 0' in trace
                if name in ('aligned', 'corrupt', 'second-nomem', 'partial-eio'):
                    assert b'held after close' in trace
        original = held_packet(clients['stock'], kind, complete[:step])
        selected = held_packet(clients['vive'], kind, complete[:step])
        assert original == selected
        (directory / 'held.bin').write_bytes(original[0])
        (directory / 'held.log').write_bytes(original[1])
        held[kind] = {'while_pipe_open': step, 'after_close': step}
        contrast = samples / 'audio-reference/chorusnoise_2ch_44kHz_s16.wav'
        status, encoded, _ = compare(products, directory / 'contrast-encode', 'ffmpeg',
                                     ['-nostdin', '-v', 'error', '-i', contrast,
                                      '-c:a', kind, '-f', kind, 'pipe:1'])
        assert status == 0 and len(encoded) > step
        alternate = directory / ('contrast.' + extension)
        alternate.write_bytes(encoded)
        for transport in ('file', 'pipe'):
            pipe = transport == 'pipe'
            case = directory / ('contrast-' + transport)
            args = [kind, 'pipe:0' if pipe else alternate, '44100', '0', '0', '-1', str(len(encoded) // step + 2)]
            code, payload, log = compare(clients, case, 'packet_client', args, encoded if pipe else None)
            assert code == 0 and payload == encoded + encoded[:step]
            assert f'held after close {step} 1 0'.encode() in log
    return {'media': rows, 'held': held, 'fate': fates}

if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    for name in ('stock','vive','samples','work'):
        p.add_argument('--'+name, type=Path, required=True)
    o = p.parse_args()
    result = check({'stock':o.stock.resolve(),'vive':o.vive.resolve()}, o.samples.resolve(), o.work.resolve())
    (o.work / 'results.json').write_text(json.dumps(result, indent=2)+'\n')
