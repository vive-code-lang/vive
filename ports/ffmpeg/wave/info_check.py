"""Compare complete filtered WAVE files and streams with the pinned FFmpeg command."""
import argparse
import json
from pathlib import Path
import random
import struct
import subprocess
import threading

from volume_pipeline import args, chunk, wave


KEYS = 'IARL IART IAS1 IAS2 IAS3 IAS4 IAS5 IAS6 IAS7 IAS8 IAS9 ICMS ICMT ICOP ICRD ICRP IDIM IDPI IENG IGNR IKEY ILGT ILNG IMED INAM IPLT IPRD IPRT ISBJ ISFT ISHP ISMP ISRC ISRF ITCH'.split()


def info(*fields):
    return chunk(b'LIST', b'INFO' + b''.join(chunk(key, value) for key, value in fields))


def fixtures():
    cases = {
        'empty-list': (info(), b''),
        'only-empty': (info((b'ICMT', b'')), b''),
        'empty-replaces-value': (info((b'INAM', b'first'), (b'INAM', b'\0unused')), b''),
        'only-unknown-and-encoder': (info((b'ZZZZ', b'unknown'), (b'ISFT', b'input software')), b''),
        'first-nul-and-odd-pad': (info((b'ICMT', b'abc\0hidden'), (b'INAM', b'12345')), b''),
        'nonzero-physical-pad': (chunk(b'LIST', b'INFOIART\x03\0\0\0abcX'), b''),
        'two-track-spellings': (info((b'IPRT', b'first'), (b'ITRK', b'second')), b''),
        'track-replaced-after-alias': (info((b'ITRK', b'first'), (b'IPRT', b'second'), (b'ITRK', b'third')), b''),
        'track-order-after-unrelated-replacement': (
            info((b'ZZZZ', b'x'), (b'IPRT', b'track two'), (b'ITRK', b'track one'), (b'ZZZZ', b'y')), b''),
        'mixed-case-and-date': (info((b'inam', b'title'), (b'IAS1', b'first'), (b'ias1', b'second'),
                                     (b'date', b'2026'), (b'ICRD', b'2027')), b''),
        'across-lists-and-data': (info((b'ICMT', b'first'), (b'ITRK', b'6')) + info((b'ICMT', b'before')),
                                  info((b'ICMT', b'after'), (b'IPRT', b'7'), (b'IART', b'after'))),
        'all-keys-reverse-order': (info(*[(k.encode(), ('value-' + k).encode()) for k in reversed(KEYS)]), b''),
    }
    for n in (32707, 32708, 32710):
        cases[f'pipe-buffer-{n}'] = (info((b'IART', b'A' * n)), b'')
    a = bytes(1 + (i * 91) % 255 for i in range(131071))
    b = bytes(33 + (i * 17) % 90 for i in range(65538))
    cases['large-replaced-and-surviving'] = (
        info((b'ICMT', a), (b'INAM', b)) + info((b'ICMT', b), (b'IART', a)), info((b'INAM', b'late')))
    for seed in range(8):
        rng = random.Random(seed)
        keys = KEYS + ['ITRK', 'date', 'ZZZZ', 'abcd', 'junk']
        lists = []
        for _ in range(5):
            fields = []
            for _ in range(24):
                key = rng.choice(keys)
                if rng.randrange(4) == 0: key = key.lower()
                value = rng.randbytes(rng.choice([0, 1, 2, 3, 8, 15, 32, 65, 129]))
                fields.append((key.encode(), value))
            lists.append(info(*fields))
        cases[f'scatter-{seed}'] = (b''.join(lists[:3]), b''.join(lists[3:]))
    return {label: wave(513, before, after) for label, (before, after) in cases.items()}


def output_info(data):
    pos = 12
    tags = None
    while pos + 8 <= len(data):
        key, n = struct.unpack_from('<4sI', data, pos)
        pos += 8
        if key == b'data': return tags
        if key == b'LIST' and data[pos:pos + 4] == b'INFO':
            at = pos + 4
            tags = []
            while at < pos + n:
                if n == 0xffffffff and data[at:at + 4] == b'data':
                    return tags
                code, size = struct.unpack_from('<4sI', data, at)
                tags.append([code.decode('ascii'), size])
                at += 8 + size + (size & 1)
        pos += n + (n & 1)
    raise ValueError('missing WAVE data')


def transcode(exe, source, data, dest, stdin, stdout, exact):
    cmd = [exe, *args('pipe:0' if stdin else source, 'pipe:1' if stdout else dest, bitexact=exact)]
    with subprocess.Popen(cmd, stdin=subprocess.PIPE if stdin else subprocess.DEVNULL,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE) as p:
        if stdin:
            # Split both headers and long values across writes.
            def feed():
                try:
                    pos = 0
                    for step in (1, 5, 13, 91, 4096):
                        p.stdin.write(data[pos:pos + step])
                        p.stdin.flush()
                        pos += step
                    while pos < len(data):
                        p.stdin.write(data[pos:pos + 997])
                        pos += 997
                finally:
                    p.stdin.close()
            writer = threading.Thread(target=feed)
            writer.start()
        result = p.stdout.read()
        error = p.stderr.read()
        if stdin: writer.join()
        assert p.wait() == 0 and not error, (cmd, error)
        if stdout: dest.write_bytes(result)
        else: assert not result
    return dest.read_bytes()


def riff_chunks(data):
    pos = 12
    while pos + 8 <= len(data):
        tag, size = struct.unpack_from('<4sI', data, pos)
        yield tag, data[pos:pos + 8 + size]
        pos += 8 + size + (size & 1)


def custody(exe, root):
    folder = root / 'scatter-0'
    chunks = [c[12:] for tag, c in riff_chunks((folder / 'in.wav').read_bytes())
              if tag == b'LIST' and c[8:12] == b'INFO']
    captured = folder / 'captured.bin'
    captured.write_bytes(b''.join(struct.pack('<Q', len(c)) + c for c in chunks))
    stock = (folder / 'file-file-exact-stock.wav').read_bytes()
    expected = folder / 'stock.list'
    expected.write_bytes(next(c for tag, c in riff_chunks(stock) if tag == b'LIST'))
    result = subprocess.run([exe, captured, expected], check=True, capture_output=True, text=True)
    assert not result.stderr, result.stderr
    report = json.loads(result.stdout)
    (root / 'info-allocations.json').write_text(json.dumps(report, indent=2) + '\n')
    return report


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--stock', type=Path, required=True)
    p.add_argument('--app', type=Path, required=True)
    p.add_argument('--out', type=Path, required=True)
    p.add_argument('--alloc-probe', type=Path)
    a = p.parse_args()
    a.out.mkdir(parents=True, exist_ok=True)
    rows = []
    for label, data in fixtures().items():
        folder = a.out / label
        folder.mkdir(exist_ok=True)
        source = folder / 'in.wav'
        source.write_bytes(data)
        for stdin in (False, True):
            for stdout in (False, True):
                for exact in (False, True):
                    route = f"{'stdin' if stdin else 'file'}-{'stdout' if stdout else 'file'}-{'exact' if exact else 'default'}"
                    outputs = []
                    for name, exe in [('stock', a.stock.resolve()), ('vive', a.app.resolve())]:
                        dest = folder / f'{route}-{name}.wav'
                        dest.unlink(missing_ok=True)
                        outputs.append(transcode(exe, source, data, dest, stdin, stdout, exact))
                    stock, vive = outputs
                    if stock != vive:
                        offset = next((i for i, pair in enumerate(zip(stock, vive)) if pair[0] != pair[1]), min(len(stock), len(vive)))
                        raise AssertionError((label, route, offset, output_info(stock), output_info(vive)))
                    rows.append({'case': label, 'route': route, 'bytes': len(vive), 'tags': output_info(vive)})
    (a.out / 'info-results.json').write_text(json.dumps(rows, indent=2) + '\n')
    if a.alloc_probe: print(custody(a.alloc_probe.resolve(), a.out))
    print(f'{len(rows)} complete WAVE outputs matched across {len(fixtures())} inputs')


if __name__ == '__main__':
    main()
