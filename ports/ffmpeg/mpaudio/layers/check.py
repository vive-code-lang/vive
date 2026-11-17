"""Compare public MPEG Layer I and II decoders with a matching stock FFmpeg."""
import argparse
import json
from pathlib import Path
import struct
import subprocess
from urllib.request import urlretrieve


def frame(layer, seq, mode, extension, *, corrupt=False):
    """A protected 48 kHz frame with active bands on both sides of the joint boundary."""
    channels = 1 if mode == 3 else 2
    # MPEG-1 Layer I at 448 kbit/s, or Layer II at 128 kbit/s (allocation table B.2a).
    header = 0xffe00000 | 3 << 19 | (4 - layer) << 17 | (14 if layer == 1 else 8) << 12
    header |= 1 << 10 | mode << 6 | extension << 4
    bands = 32 if layer == 1 else 27
    bound = (extension + 1) * 4 if mode == 1 else bands
    widths = [4] * 32 if layer == 1 else [4] * 11 + [3] * 12 + [2] * 4
    fields = []
    def put(value, width):
        fields.append(format(value, f'0{width}b'))

    # One independent and two potentially shared quantizers. For Layer II these
    # use radix 3, 5 and 9. Include their unused high codes and direct samples.
    tags = {1: 1, 5: 2, 20: 4} if layer == 2 else {1: 1 + seq % 15, 5: 4, 20: 15}
    for band, width in enumerate(widths):
        for _ in range(channels if band < bound else 1):
            put(tags.get(band, 0), width)
    codes = {(band, ch): (band + ch + seq) % 4 for band in tags for ch in range(channels)}
    if layer == 2:
        for code in codes.values():
            put(code, 2)
    covered = channels * 128 if layer == 1 else sum(map(len, fields))
    for (band, ch), code in codes.items():
        count = 1 if layer == 1 else (3, 2, 1, 2)[code]
        for group in range(count):
            put((seq * 11 + band + ch * 17 + group * 19) % 64, 6)
    for slot in range(12):
        for band, tag in tags.items():
            for ch in range(channels if band < bound else 1):
                width = tag + 1 if layer == 1 else {1: 5, 2: 7, 4: 10}[tag]
                maximum = (1 << width) - 1
                value = (0, maximum, maximum // 2, (91 * seq + 57 * slot + ch) & maximum)
                put(value[(slot + band + ch) % len(value)], width)

    payload = ''.join(fields)
    crc = 0xffff
    for bit in f'{header & 0xffff:016b}' + payload[:covered]:
        carry = (crc >> 15) ^ int(bit)
        crc = (crc << 1) & 0xffff
        if carry:
            crc ^= 0x8005
    data = int(payload + '0' * (-len(payload) % 8), 2).to_bytes((len(payload) + 7) // 8, 'big')
    framed = header.to_bytes(4, 'big') + (crc ^ int(corrupt)).to_bytes(2, 'big') + data
    size = 448 if layer == 1 else 384
    assert len(framed) <= size
    return framed.ljust(size, b'\0')


def fixtures(work):
    for layer in (1, 2):
        for mode, ext in [(0, 0), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (3, 0)]:
            name = f'l{layer}-mode{mode}-{ext}'
            def frames(corrupt=False):
                return b''.join(frame(layer, i, mode, ext, corrupt=corrupt and i == 4) for i in range(16))
            good = work / (name + '.bit')
            good.write_bytes(frames())
            yield good, layer, 'crc'
            if (mode, ext) == (1, 0):
                bad = work / (name + '-badcrc.bit')
                bad.write_bytes(frames(True))
                yield bad, layer, 'badcrc'
                short = work / (name + '-short.bit')
                short.write_bytes(good.read_bytes()[:-173])
                yield short, layer, 'normal'


def encode_layer2(exe, work):
    # Rates are kbit/s per stream. These choose each of FFmpeg's five
    # Layer II allocation tables, including both low-rate MPEG-1 tables.
    settings = [(48000, 2, 128), (44100, 2, 320), (44100, 1, 48),
                (32000, 2, 64), (22050, 2, 64)]
    for rate, channels, kbps in settings:
        pcm = bytearray()
        for i in range(rate // 3):
            for ch in range(channels):
                phase = (i * (591 + 697 * ch) + (i * i >> 5)) & 65535
                pcm.extend(struct.pack('<h', phase - 32768))
        path = work / f'l2-encode-{rate}-{channels}-{kbps}.mp2'
        subprocess.run([exe, '-v', 'error', '-y', '-f', 's16le', '-ar', str(rate),
                        '-ac', str(channels), '-i', 'pipe:0', '-c:a', 'mp2', '-b:a',
                        f'{kbps}k', '-f', 'mp2', path], input=pcm, check=True)
        yield path, 2, 'normal'


def minimp3(directory, fetch):
    revision = 'ea99364f61c14656440e8d77e9c233ccf3124633'
    names = [f'l1-fl{i}' for i in range(1, 9)] + [f'l2-fl{i}' for i in range(10, 17)]
    names += ['l2-test32', 'l2-nonstandard-test32-size', 'l2-nonstandard-fl1_fl2_ff',
              'l2-nonstandard-free_format']
    if fetch:
        directory.mkdir(parents=True, exist_ok=True)
    for stem in names:
        path = directory / (stem + '.bit')
        if fetch and not path.exists():
            urlretrieve(f'https://raw.githubusercontent.com/lieff/minimp3/{revision}/vectors/{path.name}', path)
        rule = 'demux_refusal' if stem in ('l2-nonstandard-fl1_fl2_ff', 'l2-nonstandard-free_format') else 'normal'
        yield path, int(stem[1]), rule


def compare(stock, checked, path, layer, rule, suffix):
    codec = f'mp{layer}{suffix}'
    fmt = 'f32le' if suffix else 's16le'
    flags = ['-err_detect', 'crccheck+explode', '-xerror'] if rule in ('crc', 'badcrc') else []
    args = ['-v', 'error', '-threads', '1', *flags, '-f', 'mp3', '-c:a', codec,
            '-i', str(path), '-f', fmt, 'pipe:1']
    ref, got = (subprocess.run([exe, *args], capture_output=True) for exe in (stock, checked))
    crc = ref.stderr.count(b'CRC mismatch')
    same = (ref.returncode == got.returncode and ref.stdout == got.stdout and
            crc == got.stderr.count(b'CRC mismatch'))
    if rule == 'normal':
        same &= ref.returncode == 0 and bool(ref.stdout)
    if rule == 'demux_refusal':
        same &= ref.returncode != 0 and not ref.stdout
    if rule == 'crc':
        same &= ref.returncode == 0 and bool(ref.stdout) and crc == 0
    if rule == 'badcrc':
        same &= ref.returncode != 0 and crc > 0
    return dict(input=path.name, decoder=codec, stock=ref.returncode, checked=got.returncode,
                pcm_bytes=len(ref.stdout), crc_errors=crc, equal=same)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--stock', type=Path, required=True)
    parser.add_argument('--checked', type=Path, required=True)
    parser.add_argument('--work', type=Path, required=True)
    parser.add_argument('--encode', action='store_true', help='encode Layer II streams for all five allocation tables')
    parser.add_argument('--vectors', type=Path, help='directory with the pinned minimp3 conformance vectors')
    parser.add_argument('--fetch-vectors', action='store_true')
    parser.add_argument('--layer2', type=Path, action='append', default=[], help='additional Layer II recording')
    args = parser.parse_args()
    args.work.mkdir(exist_ok=True, parents=True)
    stock, checked = args.stock.resolve(), args.checked.resolve()
    inputs = list(fixtures(args.work))
    if args.encode:
        inputs.extend(encode_layer2(stock, args.work))
    if args.vectors or args.fetch_vectors:
        inputs.extend(minimp3(args.vectors or args.work / 'vectors', args.fetch_vectors))
    inputs.extend((f, 2, 'normal') for f in args.layer2)
    records = [compare(stock, checked, f, layer, rule, suffix)
               for f, layer, rule in inputs for suffix in ('', 'float')]
    path = args.work / 'results.json'
    path.write_text(json.dumps(records, indent=2) + '\n')
    print(f'{sum(r["equal"] for r in records)}/{len(records)} decoder comparisons; '
          f'{sum(r["pcm_bytes"] for r in records)} PCM bytes, details in {path}')
    for r in records:
        if not r['equal']:
            print(r)
    return int(not all(r['equal'] for r in records))


if __name__ == '__main__':
    raise SystemExit(main())
