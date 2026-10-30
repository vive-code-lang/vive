"""Compare the AMR registrations through stock and Vive FFprobe and FFmpeg."""
import argparse
import json
import random
import re
import subprocess
from pathlib import Path


SIZES = ((13, 14, 16, 18, 20, 21, 27, 32, 6), (18, 24, 33, 37, 41, 47, 51, 59, 61, 6))
MONO = (b'#!AMR\n', b'#!AMR-WB\n')
MULTI = (b'#!AMR_MC1.0\n', b'#!AMR-WB_MC1.0\n')
LOGGER_ADDRESS = re.compile(rb'(?<= @ )0x[0-9a-fA-F]+(?=\])')


def frames(wide, count, *, silent=False):
    rng = random.Random(832 + wide)
    output = bytearray()
    for index in range(count):
        mode = index % len(SIZES[wide])
        length = SIZES[wide][mode] - 1
        output.append(mode * 8 + 4)
        output.extend(bytes(length) if silent else rng.randbytes(length))
    return bytes(output)


def fixtures(media):
    cases = {}
    for wide, name in enumerate(('nb', 'wb')):
        data = frames(wide, 116)
        cases[name + '.amr'] = MONO[wide] + data, None
        cases[name + '-silent.amr'] = MONO[wide] + frames(wide, 5, silent=True), None
        cases[name + '-raw.auto'] = data, None
        cases[name + '-raw.forced'] = data, 'amr' + name
        cases[name + '-last-fragment.amr'] = MONO[wide] + data[:-1], None
        for count in (0, 1, 2, 6, 0x7fffffff, 0x80000000, 0xffffffff):
            cases[f'{name}-count-{count}.amr'] = MULTI[wide] + count.to_bytes(4, 'little') + data[:64], None
        for length in range(5):
            cases[f'{name}-short-count-{length}.amr'] = MULTI[wide] + b'\x02\x00\x00\x00'[:length], 'amr'
    for index, magic in enumerate((*MONO, *MULTI)):
        for cut in (0, 1, 5, len(magic) - 1, len(magic)):
            cases[f'magic-{index}-{cut}.amr'] = magic[:cut], 'amr'
    cases['other-format.amr'] = b'#!AMX\n' + bytes(12), 'amr'
    for name, (data, _) in cases.items():
        (media / name).write_bytes(data)
    (media / 'audio.pcm').write_bytes(bytes(320))
    return cases


def compare(bins, media, out, tool, case, args):
    dest = out / case
    dest.mkdir()
    runs = []
    for role, bindir in bins:
        run = subprocess.run([bindir / tool, *args], cwd=media, capture_output=True, timeout=30)
        (dest / (role + '.stdout')).write_bytes(run.stdout)
        (dest / (role + '.stderr')).write_bytes(run.stderr)
        # FFmpeg's AVClass logger includes a process-local object address.
        runs.append((run.returncode, run.stdout, LOGGER_ADDRESS.sub(b'<context>', run.stderr)))
    if runs[0] != runs[1]:
        raise ValueError(f'{tool} differs on {case}. Both complete outputs are in {dest}')
    status, data, err = runs[0]
    return {'tool': tool, 'case': case, 'status': status,
            'stdout_bytes': len(data), 'stderr_bytes_after_address_normalization': len(err)}


def run(stock, selected, out):
    bins = [('stock', stock.resolve()), ('vive', selected.resolve())]
    media = out / 'inputs'
    media.mkdir(parents=True)
    cases = fixtures(media)
    rows = []
    for name, (_, forced) in cases.items():
        args = ['-v', 'error']
        if forced:
            args.extend(('-f', forced))
        args.extend(('-show_error', '-show_format', '-show_streams', '-show_packets', '-show_data',
                     '-of', 'json', '-i', name))
        rows.append(compare(bins, media, out, 'ffprobe', 'probe-' + name, args))
    for wide, name in enumerate(('nb', 'wb')):
        probe = json.loads((out / ('probe-' + name + '.amr') / 'stock.stdout').read_bytes())
        assert len(probe['packets']) == 116
        assert probe['streams'][0]['sample_rate'] == str((8000, 16000)[wide])
        for suffix, forced in (('.amr', None), ('-raw.forced', 'amr' + name)):
            args = ['-hide_banner', '-v', 'error', '-nostdin']
            if forced:
                args.extend(('-f', forced))
            args.extend(('-i', name + suffix, '-map', '0:a:0', '-c:a', 'copy', '-f', 'amr', 'pipe:1'))
            case = 'mux-' + name + suffix
            row = compare(bins, media, out, 'ffmpeg', case, args)
            assert row['status'] == 0 and (out / case / 'stock.stdout').read_bytes().startswith(MONO[wide])
            rows.append(row)
    args = ['-hide_banner', '-v', 'error', '-nostdin', '-f', 's16le', '-ar', '8000', '-ac', '1',
            '-i', 'audio.pcm', '-c:a', 'copy', '-f', 'amr', 'pipe:1']
    rejected = compare(bins, media, out, 'ffmpeg', 'mux-unsupported', args)
    assert rejected['status'] != 0
    assert b'Could not write header' in (out / 'mux-unsupported/stock.stderr').read_bytes()
    rows.append(rejected)
    (out / 'result.json').write_text(json.dumps({'inputs': len(cases), 'commands': rows}, indent=2) + '\n')
    print(f'{len(rows)} complete commands matched on {len(cases)} inputs')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--stock', type=Path, required=True, help='Directory with stock ffprobe and ffmpeg')
    parser.add_argument('--selected', type=Path, required=True, help='Directory with Vive ffprobe and ffmpeg')
    parser.add_argument('--out', type=Path, required=True, help='New directory for inputs and outputs')
    args = parser.parse_args()
    run(args.stock, args.selected, args.out)
