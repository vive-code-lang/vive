"""Verify native FLAC depths, channel order and atomic frame refusal against FFmpeg."""
import argparse
import ctypes as C
import json
import math
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))

from flac_check import (WORD, SENTINEL, checked_reference, command, crc, footer, frame, header,
                        library, raw_frame, stream_for, stream_info)
from fixtures import verify_reference
from reference import ROOT, REVISION

DEPTH_CODE = {8: 1, 12: 2, 16: 4, 20: 5, 24: 6, 32: 7}
MASKS = [4, 3, 7, 0x33, 0x607, 0x60f, 0x70f, 0x63f]
RATE = 44100


def sample_bytes(planes, depth, width):
    return b''.join((x << (width * 8 - depth)).to_bytes(width, 'little', signed=True)
                    for row in zip(*planes) for x in row)


def authored(depth, channels, mode, code):
    half = 1 << (depth - 1)
    row = [-half, half - 1, -1, 0, 1, -2, 2, -half + 1, half - 2] * 2
    planes = [row[n:] + row[:n] for n in range(channels)]
    if channels > 1:
        planes[1][:2] = [half - 1, -half]
    coded = planes
    if mode >= 8:
        a, b = planes
        side = [x - y for x, y in zip(a, b)]
        mid = [(x + y) // 2 for x, y in zip(a, b)]
        coded = {8: [a, side], 9: [side, b], 10: [mid, side]}[mode]
    packet, _ = raw_frame(mode, len(row), coded, depth, code)
    return stream_for(packet, len(row), channels, RATE, depth), planes


def raw_name(depth):
    return 's16le' if depth <= 16 else 's32le'


def mask_of(lib, stream, channels, ok=True):
    mask = WORD(SENTINEL)
    assert bool(lib.vive_flac_channel_mask(stream, len(stream), channels, C.byref(mask))) == ok
    if not ok:
        assert mask.value == SENTINEL
    return mask.value


def checked_file(lib, stream, pcm, depth, channels, *, block_sizes=None):
    params, pos = stream_info(lib, stream)
    assert params[:3] == (channels, RATE, depth)
    width = 2 if depth <= 16 else 4
    result = bytearray()
    records = []
    while pos < len(stream):
        source = stream[pos:]
        (block, mode, *_), _ = header(lib, source, params)
        got, _ = frame(lib, source, params, params[-1] * channels * width)
        assert got is not None, (depth, channels, pos)
        used, data = got
        assert len(data) == block * channels * width
        records.append((used, block, mode))
        pos += used
        result += data
    assert result == pcm, (depth, channels)
    if block_sizes is not None:
        assert [b for _, b, _ in records] == block_sizes
    return records


def commented(stream, entries):
    strings = [b'Vive fixture', *entries]
    def field(s):
        return struct.pack('<I', len(s)) + s
    body = field(strings[0]) + struct.pack('<I', len(entries)) + b''.join(map(field, entries))
    return (stream[:4] + b'\0' + stream[5:42] + b'\x84'
            + len(body).to_bytes(3, 'big') + body + stream[42:])


def riff_audio(wave):
    size, layout, data = None, None, None
    assert wave[:4] == b'RIFF' and wave[8:12] == b'WAVE'
    p = 12
    while p + 8 <= len(wave):
        kind, length = struct.unpack_from('<4sI', wave, p)
        p += 8
        if kind == b'fmt ':
            tag, _, _, _, _, size = struct.unpack_from('<HHIIHH', wave, p)
            if tag == 0xfffe:
                layout, = struct.unpack_from('<I', wave, p + 20)
        elif kind == b'data':
            data = wave[p:] if length == 0xffffffff else wave[p:p+length]
            break
        p += length + (length & 1)
    assert data is not None and size is not None
    return size, layout, data


def whole_cli(cli, ref, tmp, stream, name, depth, channels, pcm, wave=False):
    raw = raw_name(depth)
    path = tmp / (name + '.flac')
    path.write_bytes(stream)
    # Both routes exercise file admission, stdin spooling and stdout publication.
    assert command([cli, '-f', 'flac', '-i', path, '-f', raw, '-']) == pcm, name
    assert command([cli, '-f', 'flac', '-i', '-', '-f', raw, '-'], input=stream) == pcm, name
    if wave:
        codec = 'pcm_s24le' if depth > 16 else 'pcm_s16le'
        args = ['-f', 'flac', '-i', str(path), '-c:a', codec, '-f', 'wav']
        stock_path, path_out = tmp / (name + '-stock.wav'), tmp / (name + '-vive.wav')
        command([ref, '-v', 'error', '-y', *args, '-map_metadata', '-1', '-bitexact', stock_path])
        command([cli, '-y', *args, path_out])
        finite = stock_path.read_bytes()
        assert path_out.read_bytes() == finite, name
        expected = command([ref, '-v', 'error', *args, '-map_metadata', '-1', '-bitexact', 'pipe:1'])
        actual = command([cli, *args, '-'])
        # The established mono/stereo S16 CLI publishes a finite RIFF after
        # spooling the whole input. Its pipe therefore matches stock file bytes.
        if channels <= 2 and depth <= 16:
            assert actual == finite and riff_audio(actual) == riff_audio(expected), name
        else:
            assert actual == expected, (name, riff_audio(actual)[:2], riff_audio(expected)[:2])
        return riff_audio(actual)[:2]


def run(ref, cli, compiler, tmp, lake=None):
    verify_reference(ref)
    probe = ref.with_name('ffprobe')
    lib = library(compiler, os.environ.get('CC', 'cc'), tmp)
    encoded, masks, denied, cli_calls, frame_count = [], [], 0, 0, 0
    replay = []
    depths = range(4, 33)
    for depth in depths:
        for channels in range(1, 9):
            for mode in ([1, 8, 9, 10] if channels == 2 else [channels - 1]):
                stream, planes = authored(depth, channels, mode, DEPTH_CODE.get(depth, 0))
                pcm = sample_bytes(planes, depth, 2 if depth <= 16 else 4)
                assert checked_file(lib, stream, pcm, depth, channels, block_sizes=[18])[0][2] == mode
                stock = command([ref, '-v', 'error', '-f', 'flac', '-i', 'pipe:0',
                                 '-f', raw_name(depth), 'pipe:1'], input=stream)
                assert stock == pcm, (depth, channels, mode)
                assert mask_of(lib, stream, channels) == MASKS[channels - 1]
                if lake and depth in (8, 24, 32) and (channels, mode) in ((1, 0), (2, 8), (2, 9), (2, 10), (8, 7)):
                    params, pos = stream_info(lib, stream)
                    replay.append((stream[pos:], params, len(pcm), 0, (len(stream) - pos, pcm)))
                if cli and depth in (8, 24, 32):
                    whole_cli(cli, ref, tmp, stream, f'{depth}-{channels}-{mode}', depth, channels, pcm,
                              wave=mode == channels - 1)
                    cli_calls += 1
                frame_count += 1

    # Independently test actual encoder decisions and final shortened blocks.
    for channels in range(1, 9):
        for stereo in (['indep', 'left_side', 'right_side', 'mid_side'] if channels == 2 else [None]):
            count, depth = 513, 24
            planes = [[round(4_000_000*math.sin(i*.013 + ch*.09)) + (i % (ch+8)) - 4
                       for i in range(count)] for ch in range(channels)]
            for ch, row in enumerate(planes):
                row[ch], row[ch+1] = -(1 << 23), (1 << 23)-1
            source = sample_bytes(planes, depth, 3)
            pcm = sample_bytes(planes, depth, 4)
            dest = tmp / f'enc-{channels}-{stereo}.flac'
            layout = ['mono', 'stereo', '3.0', 'quad', '5.0(side)', '5.1(side)', '6.1', '7.1'][channels-1]
            command([ref, '-y', '-v', 'error', '-f', 's24le', '-ar', RATE, '-channel_layout', layout,
                     '-i', 'pipe:0', '-c:a', 'flac', '-frame_size', 128,
                     *(['-ch_mode', stereo] if stereo else []), dest], input=source)
            stream = dest.read_bytes()
            packets = json.loads(command([probe, '-v', 'error', '-show_packets', '-of', 'json', dest]))['packets']
            records = checked_file(lib, stream, pcm, depth, channels, block_sizes=[128]*4+[1])
            assert [u for u, _, _ in records] == [int(p['size']) for p in packets]
            assert command([ref, '-v', 'error', '-i', dest, '-f', 's32le', 'pipe:1']) == pcm
            if cli:
                whole_cli(cli, ref, tmp, stream, dest.stem, depth, channels, pcm)
                cli_calls += 1
            encoded.append({'channels': channels, 'requested_stereo': stereo,
                            'frame_sizes': [u for u, _, _ in records], 'assignments': sorted({m for _, _, m in records})})

    key = b'WAVEFORMATEXTENSIBLE_CHANNEL_MASK'
    for channels, name, values, expected in [
            (3, key, [b'0xb'], 0xb), (4, key.lower(), [b'0x107'], 0x107),
            (4, key, [b'263'], 0x107), (4, key, [b'0407'], 0x107),
            (4, key, [b'0x7'], MASKS[3]), (4, key, [b'0x80007'], MASKS[3]),
            (4, key, [b'0x107', b'0x33'], 0x107), (4, key, [b'bad', b'0x107'], MASKS[3])]:
        stream, planes = authored(24, channels, channels-1, 6)
        tags = [name+b'='+value for value in values]
        stream = commented(stream, [b'TITLE=channel test', *tags])
        assert mask_of(lib, stream, channels) == expected
        stock = command([ref, '-v', 'error', '-f', 'flac', '-i', 'pipe:0', '-c:a', 'pcm_s24le',
                         '-map_metadata', '-1', '-bitexact', '-f', 'wav', 'pipe:1'], input=stream)
        size, mask, audio = riff_audio(stock)
        assert (size, mask, audio) == (24, expected, sample_bytes(planes, 24, 3))
        if cli:
            whole_cli(cli, ref, tmp, stream, f'layout-{len(masks)}', 24, channels, sample_bytes(planes, 24, 4), True)
            cli_calls += 1
        masks.append({'comments': [t.decode() for t in tags], 'channels': channels, 'wave_mask': mask})

    # Reserved STREAMINFO precision and a truncated optional layout must
    # leave public output buffers and result words unpublished.
    for invalid_depth in (1, 2, 3):
        bad = stream_for(b'', 18, 1, bps=invalid_depth)
        info, offset = C.create_string_buffer(b'X'*16, 16), WORD(SENTINEL)
        assert not lib.vive_flac_stream_info(bad, len(bad), info, 16, C.byref(offset))
        assert info.raw == b'X'*16 and offset.value == SENTINEL
    mask_of(lib, stream[:44], 4, ok=False)

    # A late error in the last plane, CRC or allocation must leave both words
    # and every destination byte untouched. Include a CRC-valid wrong depth.
    for channels in (1, 2, 8):
        mode = 10 if channels == 2 else channels-1
        stream, planes = authored(32, channels, mode, 7)
        params, start = stream_info(lib, stream); packet = stream[start:]
        capacity = 18*channels*4
        result, allocations = frame(lib, packet, params, capacity)
        assert result is not None
        for deny in range(1, allocations + 1):
            assert frame(lib, packet, params, capacity, deny)[0] is None
            denied += 1
            if lake:
                replay.append((packet, params, capacity, deny, None))
        for bad_code in (3, 6):
            bad = bytearray(packet[:-2]); bad[3] = mode*16 + bad_code*2
            bad[6] = crc(bad[:6], 8, 7)
            assert frame(lib, footer(bad), params, capacity)[0] is None
        assert frame(lib, packet, params, capacity-1)[0] is None
        assert frame(lib, packet[:-1], params, capacity)[0] is None
        if channels == 8:
            # Eight verbatim subframes, 18 whole 32-bit samples per channel.
            last = bytearray(packet[:-2]); last[7 + 7*(1 + 18*4)] = 0x7e
            bad = footer(last)
            assert frame(lib, bad, params, capacity)[0] is None
            if lake:
                replay.append((bad, params, capacity, 0, None))
            if cli:
                refusal = subprocess.run([cli, '-f', 'flac', '-i', '-', '-f', 's32le', '-'],
                                         input=stream[:start] + bad, capture_output=True)
                assert refusal.returncode and not refusal.stdout
    report = {'reference_revision': REVISION, 'authored_frames': frame_count, 'legal_depths': list(depths),
            'channels': list(range(1, 9)), 'assignment_codes': list(range(11)), 'encoded_streams': encoded,
            'layout_overrides': masks, 'checked_allocation_denials': denied,
            'whole_cli_file_and_pipe_cases': cli_calls}
    if lake:
        report['lean_reference'] = checked_reference(lake, tmp, replay)
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--reference', type=Path, required=True)
    parser.add_argument('--cli', type=Path)
    parser.add_argument('--native-c', type=Path, default=ROOT/'core/.lake/build/bin/nativeC')
    parser.add_argument('--report', type=Path)
    parser.add_argument('--lake', type=Path, help='Also replay selected frames and refusals in the Lean checker.')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='vive-flac-precision-') as d:
        result = run(args.reference.resolve(), args.cli.resolve() if args.cli else None, args.native_c.resolve(), Path(d),
                     args.lake.resolve() if args.lake else None)
    if args.report:
        args.report.write_text(json.dumps(result, indent=2) + '\n')
    print(f"{result['authored_frames']} checked/reference frames, {len(result['encoded_streams'])} stock encodes, "
          f"{result['whole_cli_file_and_pipe_cases']} file/pipe CLI cases")


if __name__ == '__main__':
    main()
