"""Compare fragment-by-fragment AVCodec parser results with the stock program."""
import argparse
import gzip
import json
import random
import subprocess
from pathlib import Path


SIZES = ((13, 14, 16, 18, 20, 21, 27, 32, 6), (18, 24, 33, 37, 41, 47, 51, 59, 61, 6))


def stream(wide):
    sizes = SIZES[wide]
    rng = random.Random(523 + wide)
    data = bytearray()
    for index in range(64):
        mode = index % 16
        data.append((index % 2) * 128 + mode * 8 + 4)
        width = sizes[mode] if mode < len(sizes) else 1
        data.extend(rng.randbytes(width - 1))
    return bytes(data)


def check(stock, selected, out):
    out.mkdir()
    roles = [('stock', stock), *[(f'vive-{i + 1}', path) for i, path in enumerate(selected)]]
    rows = []
    for wide, band in enumerate(('nb', 'wb')):
        whole = stream(wide)
        for label, entity in [('all-modes', whole), ('short-frame', whole[:9]), ('empty', b'')]:
            source = out / (band + '-' + label + '.raw')
            source.write_bytes(entity)
            layouts = (0, 1, 2, 6, '6/1', '2/6') if label == 'all-modes' else (0, 1, 2, 6)
            for channels in layouts:
                layout_name = str(channels).replace('/', '-to-')
                for chunk in (1, 13, 61, 1024):
                    for complete in (0, 1):
                        tag = f'{band}-{label}-{layout_name}-{chunk}-{complete}'
                        args = [band, str(channels), str(chunk), str(complete), source]
                        observations = []
                        for role, program in roles:
                            run = subprocess.run([program, *args], capture_output=True, check=True)
                            (out / f'{tag}-{role}.gz').write_bytes(gzip.compress(run.stdout, mtime=0))
                            observations.append((run.stdout, run.stderr))
                        if any(pair != observations[0] for pair in observations[1:]):
                            raise ValueError(f'Parser output differs on {tag}')
                        calls = [line.split(b' ', 10) for line in observations[0][0].splitlines()]
                        packets = [bytes.fromhex(row[10].decode()) for row in calls if int(row[3])]
                        if label == 'all-modes' and channels == 1 and not complete:
                            assert len(packets) == 64 and b''.join(packets) == whole
                            assert all(int(row[4]) == (160, 320)[wide] for row in calls if int(row[3]))
                        rows.append({'case': tag, 'input_bytes': len(entity), 'calls': len(calls),
                                     'packets': len(packets), 'emitted_bytes': sum(map(len, packets))})
    result = {'programs': {name: str(path) for name, path in roles}, 'cases': rows}
    (out / 'result.json').write_text(json.dumps(result, indent=2) + '\n')
    print(f'{len(rows)} streams and {sum(row["calls"] for row in rows)} parser calls matched per program')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--stock', type=Path, required=True)
    parser.add_argument('--selected', type=Path, action='append', required=True)
    parser.add_argument('--out', type=Path, required=True)
    args = parser.parse_args()
    check(args.stock, args.selected, args.out)
