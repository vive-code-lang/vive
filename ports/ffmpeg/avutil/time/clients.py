"""Compare selected integer-clock fields in the actual vive-ffprobe and stock FFprobe commands."""
import argparse
import json
from pathlib import Path
import struct
import subprocess
import wave

from fractions import Fraction


FIELDS = ('format=start_time,duration:stream=index,time_base,start_pts,start_time,duration_ts,duration:'
          'packet=pts,dts,duration,pos')
SCALE_NS = 1000003
LONG_START = 1 << 42
RF64_SAMPLES = (1 << 48) + 7


def element(tag, payload):
    size = len(payload)
    width = next(n for n in range(1, 9) if size < (1 << (7 * n)) - 1)
    return (tag.to_bytes((tag.bit_length() + 7) // 8, 'big') +
            ((1 << (7 * width)) | size).to_bytes(width, 'big') + payload)


def unsigned(tag, number):
    return element(tag, number.to_bytes(max(1, (number.bit_length() + 7) // 8), 'big'))


def write_matroska(path, clocks):
    # One 138-sample mono PCM block per physical cluster. Long gaps cost no media storage.
    audio = unsigned(0x9f, 1) + unsigned(0x6264, 16) + element(0xb5, struct.pack('>f', 44117))
    track = unsigned(0xd7, 1) + unsigned(0x83, 2) + element(0x86, b'A_PCM/INT/LIT') + element(0xe1, audio)
    info = unsigned(0x2ad7b1, SCALE_NS) + element(0x4489, struct.pack('>d', clocks[-1] + 3))
    block = element(0xa3, b'\x81\0\0\x80' + bytes(276))
    clusters = b''.join(element(0x1f43b675, unsigned(0xe7, t) + block) for t in clocks)
    header = element(0x1a45dfa3, element(0x4282, b'matroska'))
    segment = element(0x1549a966, info) + element(0x1654ae6b, element(0xae, track)) + clusters
    path.write_bytes(header + element(0x18538067, segment))


def write_declared_rf64(path):
    # This deliberately has a long declared sample count and zero physical samples.
    fmt = b'fmt ' + struct.pack('<IHHIIHH', 16, 1, 1, 44117, 88234, 2, 16)
    ds64 = b'ds64' + struct.pack('<IQQQI', 28, 72, 0, RF64_SAMPLES, 0)
    path.write_bytes(b'RF64\xff\xff\xff\xffWAVE' + ds64 + fmt + b'data\xff\xff\xff\xff')


def fixtures(directory):
    directory.mkdir(exist_ok=True, parents=True)
    clocks = {'long-start.mkv': [LONG_START, LONG_START + 7, LONG_START + 53],
              'distant-packets.mkv': [3, 86, 10000000017]}
    for name, ticks in clocks.items():
        write_matroska(directory / name, ticks)
    pcm = directory / 'awkward.wav'
    with wave.open(str(pcm), 'wb') as out:
        out.setparams((1, 2, 11027, 170003, 'NONE', ''))
        out.writeframes(bytes(2 * 170003))
    rf64 = directory / 'rf64-empty.wav'
    write_declared_rf64(rf64)
    return [*[directory / name for name in clocks], pcm, rf64], clocks


def probe(exe, path, pipe):
    address = 'pipe:0' if pipe else path
    args = [exe, '-v', 'error', '-of', 'json', '-show_entries', FIELDS, address]
    result = subprocess.run(args, input=path.read_bytes() if pipe else None,
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if result.returncode:
        raise RuntimeError(f'{path.name}, {address}, {exe}: {result.stderr.decode()}')
    return json.loads(result.stdout)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--app', type=Path, required=True)
    parser.add_argument('--stock', type=Path, required=True, help='stock ffprobe executable')
    parser.add_argument('--work', type=Path, required=True)
    parser.add_argument('--report', type=Path)
    parser.add_argument('--app-revision', help='source revision used to build the checked client')
    args = parser.parse_args()
    paths, clocks = fixtures(args.work)
    observations = []
    for path in paths:
        for pipe in (False, True):
            stock = probe(args.stock, path, pipe)
            checked = probe(args.app, path, pipe)
            if checked != stock:
                raise AssertionError(f'{path.name}, {"pipe" if pipe else "file"}: {checked} != {stock}')
            packets = stock.get('packets', [])
            stream = stock['streams'][0]
            if path.name in clocks:
                if [p['pts'] for p in packets] != clocks[path.name] or Fraction(stream['time_base']) != Fraction(SCALE_NS, 10**9):
                    raise AssertionError(f'{path.name}: physical timestamps or timebase')
                first_us = (clocks[path.name][0] * SCALE_NS + 500) // 1000
                expected = f'{first_us * (1.0 / 1000000):.6f}'
                if stock['format']['start_time'] != expected:
                    raise AssertionError(f'{path.name}: exact first microsecond {first_us}')
            elif path.name == 'rf64-empty.wav':
                if packets or stream['duration_ts'] != RF64_SAMPLES:
                    raise AssertionError(f'{path.name}: declared clock and empty payload')
            elif not pipe and stream['duration_ts'] != 170003:
                raise AssertionError(f'{path.name}: seekable sample count')
            observations.append({'file': path.name, 'input': 'pipe' if pipe else 'file',
                                 'packet_count': len(packets), 'stream': stream, 'format': stock['format'],
                                 'first_packet': packets[0] if packets else None,
                                 'last_packet': packets[-1] if packets else None})
    report = {'arithmetic_revision': '9f042a44311ed940436730e73c0890881e511426',
              'app_revision': args.app_revision,
              'stock': subprocess.check_output([args.stock, '-version']).decode().splitlines()[0],
              'ffmpeg_revision': '239f2c733de417201d7ad3b3b8b0d9b63285b2b1',
              'fields': FIELDS, 'observations': observations}
    data = json.dumps(report, indent=2) + '\n'
    if args.report:
        args.report.write_text(data)
    else:
        print(data, end='')


if __name__ == '__main__':
    main()
