"""Compare PCM emitted by the actual narrowband and wideband AMR decoders."""
import argparse
import json
import random
import re
import subprocess
from pathlib import Path


WIDTHS = ((13, 14, 16, 18, 20, 21, 27, 32), (18, 24, 33, 37, 41, 47, 51, 59, 61))
MAGIC = (b'#!AMR\n', b'#!AMR-WB\n')
MULTI = (b'#!AMR_MC1.0\n', b'#!AMR-WB_MC1.0\n')
LOGGER_ADDRESS = re.compile(rb'(?<= @ )0x[0-9a-fA-F]+(?=\])')


def packet(wide, mode, rng, silent=False):
    count = WIDTHS[wide][mode] - 1
    return bytes([mode * 8 + 4]) + (bytes(count) if silent else rng.randbytes(count))


def fixtures(inputs, extra):
    cases = {}
    for wide, band in enumerate(('nb', 'wb')):
        rng = random.Random(1665 + wide)
        modes = range(len(WIDTHS[wide]))
        for mode in modes:
            payload = b''.join(packet(wide, mode, rng, k % 3 == 0) for k in range(12))
            cases[f'{band}-mode-{mode}.amr'] = MAGIC[wide] + payload, 12
        mixed = b''.join(packet(wide, k % len(modes), rng) for k in range(64))
        cases[band + '-mixed.amr'] = MAGIC[wide] + mixed, 64
        cases[band + '-two-channel.amr'] = MULTI[wide] + (2).to_bytes(4, 'little') + mixed, None
        cases[band + '-fragment.amr'] = MAGIC[wide] + mixed[:-3], None
    if extra:
        for f in sorted(extra.iterdir()):
            if f.is_file() and f.suffix.lower() in ('.amr', '.awb'):
                cases['encoded-' + f.name] = f.read_bytes(), None
    for name, (data, _) in cases.items():
        (inputs / name).write_bytes(data)
    return cases


def run(stock, selected, out, extra=None):
    inputs = out / 'inputs'
    inputs.mkdir(parents=True)
    roles = [('stock', stock.resolve()), *[(f'vive-{i + 1}', p.resolve()) for i, p in enumerate(selected)]]
    results = []
    for name, (_, frames) in fixtures(inputs, extra).items():
        for encoding, fmt, width in [('pcm_s16le', 's16le', 2), ('pcm_f32le', 'f32le', 4)]:
            dest = out / name / fmt
            dest.mkdir(parents=True)
            rows = []
            for role, ffmpeg in roles:
                args = [ffmpeg, '-hide_banner', '-v', 'error', '-nostdin', '-threads', '1', '-i', name,
                        '-map', '0:a:0', '-c:a', encoding, '-f', fmt, 'pipe:1']
                proc = subprocess.run(args, cwd=inputs, capture_output=True, timeout=30)
                (dest / (role + '.pcm')).write_bytes(proc.stdout)
                (dest / (role + '.stderr')).write_bytes(proc.stderr)
                rows.append((proc.returncode, proc.stdout, LOGGER_ADDRESS.sub(b'<context>', proc.stderr)))
            if any(row != rows[0] for row in rows[1:]):
                raise ValueError(f'{name} {fmt} differs. Inspect the outputs under {dest}.')
            status, data, _ = rows[0]
            if frames is not None:
                samples = 160 if name.startswith('nb') else 320
                assert status == 0 and len(data) == frames * samples * width, (name, status, len(data))
            results.append({'input': name, 'format': fmt, 'status': status, 'pcm_bytes': len(data)})
    (out / 'result.json').write_text(json.dumps({'programs': dict((r, str(p)) for r, p in roles),
                                                'comparisons': results}, indent=2) + '\n')
    print(f'{len(results)} decoded PCM streams matched, {sum(r["pcm_bytes"] for r in results)} bytes per program')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--stock', type=Path, required=True)
    parser.add_argument('--selected', type=Path, required=True, action='append')
    parser.add_argument('--out', type=Path, required=True)
    parser.add_argument('--extra-inputs', type=Path)
    args = parser.parse_args()
    run(args.stock, args.selected, args.out, args.extra_inputs)
