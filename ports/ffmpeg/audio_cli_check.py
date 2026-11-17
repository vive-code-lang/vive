"""Compare standalone PCM conversion, RIFF framing and wide FLAC with the pinned FFmpeg CLI."""
import argparse
import json
import os
from pathlib import Path
import random
import select
import struct
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from fixtures import command, format_fields, riff

WIDTH = {'u8': 1, 's16le': 2, 's24le': 3, 's24be': 3, 's32le': 4, 'alaw': 1, 'mulaw': 1}
WAVE_PCM = ('u8', 's16le', 's24le', 's32le')
RATE = 48000


def run(argv, data=b''):
    p = subprocess.run(argv, input=data, capture_output=True, timeout=30)
    if p.returncode:
        raise AssertionError(f'{argv}: {p.stderr.decode(errors="replace")}')
    return p.stdout


def args(program, stock, srcfmt, source, dstfmt, dest, channels, codec=None):
    return command(program, 'ffmpeg' if stock else 'vive', srcfmt, source, dstfmt, dest,
                   rate=None if srcfmt in ('wav', 'flac') else RATE, channels=channels, out_codec=codec)


def samples(fmt, channels, frames=137):
    n = WIDTH[fmt] * channels * frames
    seed = bytes((0, 0, 0, 0, 127, 127, 127, 127, 128, 128, 128, 128, 255, 255, 255, 255))
    return (seed + random.Random(229 + channels).randbytes(n))[:n]


def chunks(file, open_size=False):
    assert file[:4] == b'RIFF' and file[8:12] == b'WAVE'
    assert int.from_bytes(file[4:8], 'little') == (0xffffffff if open_size else len(file) - 8)
    fields = {}
    pos = 12
    while pos < len(file):
        name = file[pos:pos+4]
        size = int.from_bytes(file[pos+4:pos+8], 'little')
        pos += 8
        if open_size and name == b'data':
            assert size == 0xffffffff
            fields[name] = file[pos:]
            return fields
        assert size <= len(file) - pos
        fields[name] = file[pos:pos+size]
        pos += size + (size & 1)
    assert pos == len(file) and not open_size
    return fields


def option_cases(cli, temp):
    samples = (-32768, -4, -2, -1, 0, 2, 3, 32767)
    pcm = struct.pack('<8h', *samples)
    source = riff([(b'fmt ', format_fields(tag=1, channels=1, rate=8000, bits=16)), (b'data', pcm)])
    target = temp/'options.wav'
    command = [cli, '-y', '-loglevel', 'error', '-f', 'wav', '-ar', 'invalid', '-ar', ' +8000',
               '-i', 'pipe:0', '-f', 'wav', '-c:a', 'pcm_s16le', '-bitexact']
    gains = [('volume=volume=0x1.8p-1:precision=fixed', 192),
             ('volume=1.953125e-3:precision=fixed', 1),
             ('volume=-0:precision=fixed', 0)]
    for spelling, gain in gains:
        run([*command, '-filter:a', spelling, target], source)
        actual = chunks(target.read_bytes())[b'data']
        assert actual == struct.pack('<8h', *((x * gain + 128) >> 8 for x in samples)), spelling
    refusals = [('-af', 'volume=nan:precision=fixed'), ('-af', 'volume=-1:precision=fixed'),
                ('-af', 'volume=1:precision=float'), ('-ac', '2'), ('-rf64', 'invalid')]
    for option in refusals:
        target.write_bytes(b'owned by caller')
        result = subprocess.run([*command, *option, target], input=source, capture_output=True)
        assert result.returncode == 2 and target.read_bytes() == b'owned by caller', option
    return len(gains) + len(refusals)


def check(cli, stock, temp, flac):
    counts = {k: 0 for k in ('raw', 'wave', 'flac', 'refusals')}
    counts['options'] = option_cases(cli, temp)
    for src in WIDTH:
        for dst in WIDTH:
            channels = 2
            data = samples(src, channels, 6001)  # Cross the read block at a nonmultiple of a PCM24 stereo frame.
            actual = run(args(cli, False, src, '-', dst, '-', channels), data)
            expected = run(args(stock, True, src, '-', dst, '-', channels), data)
            assert actual == expected and len(actual) == 6001 * channels * WIDTH[dst], (src, dst)
            counts['raw'] += 1
    for fmt in WAVE_PCM:
        for channels in (1, 2, 6, 8):
            data = samples(fmt, channels)
            files = [temp/f'{fmt}-{channels}-{who}.wav' for who in ('stock', 'vive')]
            for prog, native, dest in zip((stock, cli), (True, False), files):
                run(args(prog, native, fmt, '-', 'wav', dest, channels, 'pcm_'+fmt), data)
            a, b = [chunks(f.read_bytes()) for f in files]
            assert a[b'fmt '] == b[b'fmt '] and a[b'data'] == b[b'data'] == data, (fmt, channels)
            # Regular-file decoding and whole-frame streaming decoding must agree with stock.
            expected = run(args(stock, True, 'wav', files[0], 's32le', '-', channels))
            assert run(args(cli, False, 'wav', files[0], 's32le', '-', channels)) == expected
            assert run(args(cli, False, 'wav', '-', 's32le', '-', channels), files[0].read_bytes()) == expected
            counts['wave'] += 1
    for fmt in ('u8', 's24le', 's32le'):
        data = samples(fmt, 1, 7)
        streams = [run(args(p, ref, fmt, '-', 'wav', '-', 1, 'pcm_'+fmt), data)
                   for p, ref in ((stock, True), (cli, False))]
        a, b = [chunks(s, open_size=True) for s in streams]
        assert a[b'data'] == b[b'data'] == data and a[b'fmt '] == b[b'fmt '], fmt
        counts['wave'] += 1
        # A nonseekable WAVE input has no finite data length; re-mux it using retained format metadata.
        target = temp/f'open-{fmt}-to-file.wav'
        run(args(cli, False, 'wav', '-', 'wav', target, 1, 'pcm_'+fmt), streams[0])
        assert chunks(target.read_bytes())[b'data'] == data
        counts['wave'] += 1
    # This open-input path can publish its checked header before the producer closes the pipe.
    p = subprocess.Popen(args(cli, False, 's24le', '-', 'wav', '-', 2, 'pcm_s24le'),
                         stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    try:
        assert select.select([p.stdout], [], [], 5)[0], 'wide WAVE header waits for input EOF'
        prefix = os.read(p.stdout.fileno(), 12)
        tail, err = p.communicate(samples('s24le', 2, 1), timeout=5)
        assert p.returncode == 0, err
        assert chunks(prefix+tail, open_size=True)[b'data'] == samples('s24le', 2, 1)
    finally:
        if p.poll() is None:
            p.kill(); p.wait()
    counts['wave'] += 1
    for fmt in WAVE_PCM + ('s24be',):
        p = subprocess.run(args(cli, False, fmt, '-', 's32le', '-', 2), input=b'\0', capture_output=True)
        assert p.returncode != 0 and not p.stdout, fmt
        counts['refusals'] += 1
    # Streaming conversion publishes only complete frames. A seekable WAVE destination
    # validates the complete raw input before committing its header.
    one_frame = samples('s24le', 2, 1)
    p = subprocess.run(args(cli, False, 's24le', '-', 'wav', '-', 2, 'pcm_s24le'),
                       input=one_frame+b'\xff', capture_output=True)
    assert p.returncode != 0 and chunks(p.stdout, open_size=True)[b'data'] == one_frame
    target = temp/'incomplete.wav'
    p = subprocess.run(args(cli, False, 's24le', '-', 'wav', target, 2, 'pcm_s24le'),
                       input=one_frame+b'\xff', capture_output=True)
    assert p.returncode != 0 and target.read_bytes() == b''
    counts['refusals'] += 2
    if flac:
        for channels in (1, 2, 3, 6, 8):
            raw = samples('s24le', channels, 5200)
            src = temp/f'wide-{channels}.flac'
            run(args(stock, True, 's24le', '-', 'flac', src, channels), raw)
            for fmt in WAVE_PCM + ('s24be', 'alaw', 'mulaw'):
                if channels > 2 and fmt in ('alaw', 'mulaw'):
                    continue
                expected = run(args(stock, True, 'flac', src, fmt, '-', channels))
                actual = run(args(cli, False, 'flac', src, fmt, '-', channels))
                assert expected == actual, (channels, fmt)
                if fmt == 's24le':
                    assert actual == raw
                counts['flac'] += 1
            targets = [temp/f'flac-{channels}-{who}.wav' for who in ('stock', 'vive')]
            for prog, ref, dest in zip((stock, cli), (True, False), targets):
                run(args(prog, ref, 'flac', src, 'wav', dest, channels, 'pcm_s24le'))
            a, b = [chunks(t.read_bytes()) for t in targets]
            assert a[b'data'] == b[b'data'] == raw and a[b'fmt '] == b[b'fmt '], channels
            counts['flac'] += 1
            if channels == 2:
                truncated = src.read_bytes()[:-1]
                p = subprocess.run(args(cli, False, 'flac', '-', 's24le', '-', channels),
                                   input=truncated, capture_output=True)
                assert p.returncode != 0 and 0 < len(p.stdout) < len(raw) and raw.startswith(p.stdout)
                target = temp/'truncated-flac.wav'
                p = subprocess.run(args(cli, False, 'flac', '-', 'wav', target, channels, 'pcm_s24le'),
                                   input=truncated, capture_output=True)
                assert p.returncode != 0 and target.read_bytes() == b''
                counts['refusals'] += 2
                unknown = bytearray(src.read_bytes())
                assert unknown[:4] == b'fLaC' and (unknown[4] & 0x7f) == 0
                info = int.from_bytes(unknown[18:26], 'big') & ~((1 << 36) - 1)
                unknown[18:26] = info.to_bytes(8, 'big')
                dest = temp/'unknown-total.wav'
                run(args(cli, False, 'flac', '-', 'wav', dest, channels, 'pcm_s24le'), unknown)
                assert chunks(dest.read_bytes())[b'data'] == raw
                counts['flac'] += 1
    return counts


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--cli', type=Path, required=True)
    ap.add_argument('--reference', type=Path, required=True)
    ap.add_argument('--flac', action='store_true')
    ap.add_argument('--report', type=Path)
    options = ap.parse_args()
    with tempfile.TemporaryDirectory() as temp:
        result = check(options.cli.resolve(), options.reference.resolve(), Path(temp), options.flac)
    if options.report:
        options.report.write_text(json.dumps(result, indent=2)+'\n')
    print('audio CLI:', result)


if __name__ == '__main__':
    main()
