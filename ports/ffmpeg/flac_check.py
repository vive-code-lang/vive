"""Cross-check complete checked S16 FLAC frames and the standalone CLI against FFmpeg."""
import argparse
import ctypes as C
import json
import math
import os
from pathlib import Path
import random
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from reference import ROOT, REVISION, RELEASE

WORD = C.c_uint64
BYTES = (C.c_void_p, C.c_size_t)
SENTINEL = 0xdededead76543210
CONSUMED_SENTINEL = 0x1234567890abcdef
RFC_D1 = bytes.fromhex("664c6143800000221000100000000f00000f0ac442f0000000013e84b41807dc690307586a3dad1a2e0f"
                       "fff869180000bf0358fd03128baa9a")

# The hook intercepts only Vive owners in this test link. FFmpeg's allocator is independent.
ALLOC = '''#include <stddef.h>
#include <stdlib.h>
static size_t calls, deny;
static void *owners[4];
void flac_test_reset(size_t n) { for (size_t j=0;j<4;j++) if (owners[j]) abort(); calls=0; deny=n; }
size_t flac_test_calls(void) { return calls; }
static void *flac_test_calloc(size_t n, size_t s) {
    if (++calls == deny) return NULL;
    void *p=calloc(n,s); if (!p) return NULL;
    for (size_t j=0;j<4;j++) if (!owners[j]) { owners[j]=p; return p; }
    abort();
}
static void flac_test_free(void *p) {
    if (!p) return;
    for (size_t j=0;j<4;j++) if (owners[j]==p) { owners[j]=NULL; free(p); return; }
    abort();
}
#define VV_CALLOC flac_test_calloc
#define VV_FREE flac_test_free
'''


def command(argv, **kw):
    return subprocess.run([str(x) for x in argv], check=True, stdout=subprocess.PIPE, **kw).stdout


def library(compiler, cc, tmp):
    objects = []
    hook = tmp / 'alloc.h'
    hook.write_text(ALLOC)
    for name in ('flac_frame', 'flac_frame_header', 'flac_stream_info'):
        module = 'flac' if name == 'flac_frame' else 'flac_framing'
        c, obj = tmp / (name + '.c'), tmp / (name + '.o')
        c.write_bytes(command([compiler, 'export', HERE / (module + '.vive'), name, 'vive_' + name]))
        options = ['-include', hook] if name == 'flac_frame' else []
        command([cc, '-std=c11', '-O2', '-fPIC', '-I', ROOT / 'core/runtime', *options, '-c', c, '-o', obj])
        objects.append(obj)
    so = tmp / 'flac.so'
    command([cc, '-shared', *objects, '-o', so])
    lib = C.CDLL(str(so))
    for name, args in [('frame', [*BYTES, *BYTES, WORD, WORD, WORD, WORD]),
                       ('frame_header', [*BYTES, WORD, WORD, WORD, WORD, WORD, *BYTES]),
                       ('stream_info', [*BYTES, *BYTES])]:
        fn = getattr(lib, 'vive_flac_' + name)
        outputs = [C.POINTER(WORD)] * (2 if name == 'frame' else 1)
        fn.argtypes, fn.restype = [*args, *outputs], C.c_bool
    lib.flac_test_reset.argtypes = [C.c_size_t]
    lib.flac_test_calls.argtypes, lib.flac_test_calls.restype = [], C.c_size_t
    return lib


def frame(lib, src, params, cap, deny=0):
    data = C.create_string_buffer(bytes(src))
    dst = (C.c_ubyte * (cap + 2))(*([0xA5] * (cap + 2)))
    pcm, used = WORD(SENTINEL), WORD(CONSUMED_SENTINEL)
    lib.flac_test_reset(deny)
    ok = lib.vive_flac_frame(data, len(src), C.byref(dst, 1), cap, *params, C.byref(pcm), C.byref(used))
    calls = lib.flac_test_calls()
    lib.flac_test_reset(0)  # Reaching this point proves every tracked owner was released.
    assert dst[0] == dst[-1] == 0xa5
    if not ok:
        assert (pcm.value, used.value) == (SENTINEL, CONSUMED_SENTINEL)
        assert bytes(dst) == b'\xa5' * len(dst)
        return None, calls
    size, consumed = pcm.value, used.value
    assert 0 < consumed <= len(src) and 0 < size <= cap
    assert bytes(dst)[1 + size:] == b'\xa5' * (cap + 1 - size)
    return (consumed, bytes(dst)[1:1 + size]), calls


def stream_info(lib, stream):
    info, next_byte = C.create_string_buffer(16), WORD(SENTINEL)
    assert lib.vive_flac_stream_info(stream, len(stream), info, 16, C.byref(next_byte))
    return struct.unpack('<IIII', info.raw), next_byte.value


def header(lib, packet, params):
    info, first = C.create_string_buffer(20), WORD(SENTINEL)
    assert lib.vive_flac_frame_header(packet, len(packet), 0, *params, info, 20, C.byref(first))
    return struct.unpack('<IIIII', info.raw), first.value


def crc(data, width, polynomial):
    value, mask = 0, (1 << width) - 1
    for byte in data:
        value ^= byte << (width - 8)
        for _ in range(8):
            value = ((value << 1) ^ (polynomial if value >> (width - 1) else 0)) & mask
    return value


def footer(body):
    return body + crc(body, 16, 0x8005).to_bytes(2, 'big')


def raw_frame(mode, count, planes):
    # Independent test packets contain only constant or verbatim fields. Pack
    # the subframes contiguously so 17-bit side data exercises footer padding.
    octets = 1 if count <= 256 else 2
    h = bytes([255, 248, 0x60 if octets == 1 else 0x70, (mode << 4) | 8, 0]) + (count - 1).to_bytes(octets, 'big')
    h += bytes([crc(h, 8, 7)])
    fields = []
    for index, samples in enumerate(planes):
        width = 17 if (mode == 9 and index == 0) or (mode in (8, 10) and index == 1) else 16
        fields.append((0 if len(samples) == 1 else 2, 8))
        fields.extend((sample, width) for sample in samples)
    bits, length = 0, 0
    for value, width in fields:
        bits = (bits << width) + (value & ((1 << width) - 1))
        length += width
    pad = -length % 8
    return footer(h + (bits << pad).to_bytes((length + pad) // 8, 'big')), pad


def stream_for(packet, count, channels, rate=44100):
    props = (rate << 44) | ((channels - 1) << 41) | (15 << 36) | count
    info = struct.pack('>HH', max(16, count), max(16, count)) + bytes(6) + props.to_bytes(8, 'big') + bytes(16)
    return b'fLaC\x80\x00\x00\x22' + info + packet


def vectors(lib, decode):
    params, start = stream_info(lib, RFC_D1)
    got, _ = decode(RFC_D1[start:], params, 4)
    assert got == (15, bytes.fromhex('f463b028'))
    cases = [('rfc-9639-d1', RFC_D1, got[1])]
    left = ([-32768, 32767, -4, 1, -1, 0, 2, 222] * 3)[:17]
    right = ([32767, -32768, 1, -2, -1, 0, -3, 444] * 3)[:17]
    for mode in (0, 1, 8, 9, 10):
        channels = 1 if mode == 0 else 2
        side = [a - b for a, b in zip(left, right)]
        mid = [(a + b) // 2 for a, b in zip(left, right)]
        planes = {0: [left], 1: [left, right], 8: [left, side], 9: [side, right], 10: [mid, side]}[mode]
        packet, _ = raw_frame(mode, len(left), planes)
        expected = b''.join(struct.pack('<h', a) if channels == 1 else struct.pack('<hh', a, b)
                            for a, b in zip(left, right))
        params = (channels, 44100, 16, len(left))
        got, calls = decode(packet + b'next frame', params, len(expected) + 3)
        assert got == (len(packet), expected) and calls == channels
        for deny in range(1, calls + 1):
            assert decode(packet, params, len(expected), deny)[0] is None
        cases.append((f'verbatim-assignment-{mode}', stream_for(packet, len(left), channels), expected))
    params = (2, 44100, 16, 65535)
    maximum, _ = raw_frame(10, 65535, [[-20], [-1]])
    full_pcm = struct.pack('<hh', -20, -19) * 65535
    assert decode(maximum, params, len(full_pcm))[0] == (len(maximum), full_pcm)
    cases.append(('maximum-stereo-block', stream_for(maximum, 65535, 2), full_pcm))
    packet, pad = raw_frame(8, 17, [[32767], [1]])
    assert pad != 0 and decode(packet, params, 68)[0] is not None
    bad_pad = bytearray(packet[:-2])
    bad_pad[-1] |= 1
    bad_header = bytearray(packet[:-2])
    bad_header[6] ^= 1
    high, _ = raw_frame(8, 17, [[32767], [-1]])  # right would be 32768.
    low, _ = raw_frame(9, 17, [[-1], [-32768]])  # left would be -32769.
    negative = {'crc8': footer(bad_header), 'crc16': packet[:-1] + bytes([packet[-1] ^ 1]),
                'nonzero-padding-with-valid-crc': footer(bad_pad), 'reconstructed-too-high': high,
                'reconstructed-too-low': low}
    for broken in negative.values():
        assert decode(broken, params, 68)[0] is None
    for end in range(len(packet)):
        assert decode(packet[:end], params, 68)[0] is None
    for cap in (0, 1, 67):
        assert decode(packet, params, cap)[0] is None
    for other in [(1,44100,16,65535), (2,44100,24,65535), (2,44100,16,16)]:
        assert decode(packet, other, 68)[0] is None
    negative['truncated-footer'] = packet[:-1]
    negative['truncated-body'] = packet[:8]
    return (cases, {name: stream_for(bytes(broken), 17, 2) for name, broken in negative.items()},
            [stream_for(packet[:end], 17, 2) for end in range(len(packet))])


def signal(kind, channels, count, rate):
    rng = random.Random(9639)
    out = bytearray()
    for i in range(count):
        if kind == 'silence': a = b = 0
        elif kind == 'noise': a, b = (rng.randrange(-32768, 32768) for _ in range(2))
        else:
            a = round(16000 * math.sin(i * 2 * math.pi * 440 / rate) + 4200 * math.sin(i * 2 * math.pi * 701 / rate))
            b = a + i % 15 - 7 if kind == 'correlated' else round(19000 * math.sin(i * 2 * math.pi * 193 / rate))
        out += struct.pack('<h', a) if channels == 1 else struct.pack('<hh', a, b)
    return bytes(out)


def cli_pcm(cli, stream):
    return command([cli, '-f', 'flac', '-i', '-', '-f', 's16le', '-'], input=stream)


def oracle_pcm(reference, source):
    return command([reference, '-v', 'error', '-xerror', '-f', 'flac', '-i', source,
                    '-map', '0:a:0', '-acodec', 'pcm_s16le', '-f', 's16le', 'pipe:1'])


def differential(lib, decode, ref, probe, cli, tmp, notes):
    combinations = [('silence0', 'silence', 1, 8000, 0, []), ('noise5', 'noise', 1, 48000, 5, []),
                    ('fixed0', 'tone', 1, 44100, 0, ['-lpc_type', 'fixed', '-min_prediction_order', 2, '-max_prediction_order', 2]),
                    ('lpc12', 'tone', 2, 44100, 12, ['-ch_mode', 'indep', '-lpc_type', 'cholesky', '-min_prediction_order', 8, '-max_prediction_order', 8]),
                    ('left5', 'correlated', 2, 44100, 5, ['-ch_mode', 'left_side']),
                    ('right5', 'correlated', 2, 44100, 5, ['-ch_mode', 'right_side']),
                    ('mid12', 'correlated', 2, 44100, 12, ['-ch_mode', 'mid_side'])]
    report, observed, swept = [], set(), set()
    for name, kind, channels, rate, level, options in combinations:
        pcm = signal(kind, channels, 1319, rate)
        path = tmp / (name + '.flac')
        command([ref, '-v','error','-f','s16le','-ar',rate,'-ac',channels,'-i','pipe:0',
                 '-c:a','flac','-compression_level',level,'-frame_size',128,*options,
                 '-metadata','title=checked FLAC frame differential','-f','flac',path], input=pcm)
        stream = path.read_bytes()
        assert oracle_pcm(ref, path) == pcm
        params, at = stream_info(lib, stream)
        assert params[:3] == (channels, rate, 16)
        container = json.loads(command([probe, '-v','error','-f','flac','-show_packets',
                                        '-show_entries','packet=pos,size:format_tags=title','-of','json',path]))
        assert container['format']['tags']['title'] == 'checked FLAC frame differential'
        metadata_bytes, packets = at, container['packets']
        got, modes, styles = bytearray(), set(), set()
        for p in packets:
            n = int(p['size'])
            assert at == int(p['pos'])
            segment = stream[at:]
            (count, mode, _, _, _), first = header(lib, segment, params)
            tag = (segment[first] >> 1) & 63
            if tag < 2:
                style = ('constant', 'verbatim')[tag]
            elif 8 <= tag <= 12:
                style = 'fixed'
            else:
                assert 32 <= tag <= 63, tag
                style = 'lpc'
            modes.add(mode)
            styles.add(style)
            observed.add(style)
            result, calls = decode(segment, params, count * channels * 2)
            assert result is not None and (result[0], len(result[1])) == (n, count * channels * 2), (name, at)
            if (channels, calls) not in swept:
                for deny in range(1, calls + 1):
                    assert decode(segment, params, count * channels * 2, deny)[0] is None
                swept.add((channels, calls))
            got += result[1]
            at += n
        assert at == len(stream) and got == pcm and len(packets) > 1
        if cli:
            assert cli_pcm(cli, stream) == pcm
            out = tmp / (name + '.s16le')
            command([cli, '-f', 'flac', '-i', path, '-f', 's16le', out])
            assert out.read_bytes() == pcm
        report.append(dict(name=name, compression_level=level, channels=channels, rate=rate, frames=len(packets),
                           assignments=sorted(modes), first_subframe_types=sorted(styles), metadata_bytes=metadata_bytes, pcm_bytes=len(pcm)))
    assert observed == {'constant','verbatim','fixed','lpc'}, observed
    for name, stream, pcm in notes:
        path = tmp / (name + '.flac')
        path.write_bytes(stream)
        assert oracle_pcm(ref, path) == pcm
        if cli:
            assert cli_pcm(cli, stream) == pcm
    return report, sorted(swept)


# Walk the residual fields independently of the codec, without predicting any
# PCM. This locates the next partition and the padding from the actual bits.
def lpc32_layout(packet, first, count):
    cursor = first * 8
    limit = (len(packet) - 2) * 8

    def bits(width):
        nonlocal cursor
        start = cursor
        cursor += width
        assert cursor <= limit
        word = int.from_bytes(packet[start // 8:(cursor + 7) // 8], 'big')
        return (word >> (-cursor % 8)) & ((1 << width) - 1)

    assert bits(8) == 126  # LPC32, no wasted bits, mono S16.
    cursor += 32 * 16
    precision = bits(4) + 1
    shift = bits(5)
    cursor += 32 * precision
    method = bits(2)
    assert method in (0, 1)
    partition_bit = cursor
    order = bits(4)
    partitions = 1 << order
    assert count % partitions == 0
    per_partition = count // partitions
    first_samples = per_partition - 32
    assert first_samples >= 0
    first_parameter_bit = cursor
    for index in range(partitions):
        parameter = bits(4 + method)
        if index == 0:
            first_parameter = parameter
        samples = first_samples if index == 0 else per_partition
        if parameter == (1 << (4 + method)) - 1:
            raw_width = bits(5)
            cursor += samples * raw_width
        else:
            for _ in range(samples):
                while not bits(1):
                    pass
                cursor += parameter
        if index == 0:
            second_parameter_bit = cursor
    end = cursor
    assert 0 <= limit - end <= 7 and bits(limit - end) == 0
    assert footer(packet[:-2]) == packet
    return {'packet_bytes': len(packet), 'subframe_bit': first * 8, 'predictor_order': 32,
            'coefficient_precision': precision, 'prediction_shift': shift, 'residual_method': method,
            'partition_order_bit': partition_bit, 'partition_order': order,
            'first_parameter_bit': first_parameter_bit, 'first_parameter': first_parameter,
            'first_residual_count': first_samples, 'second_parameter_bit': second_parameter_bit,
            'subframe_end_bit': end}


def lpc32_files(lib, decode, ref, probe, cli, tmp):
    count, cycles = 4096, 8
    pcm = b''.join(struct.pack('<h', (i * 33 % 20000) - 10000) for i in range(count * cycles))
    cases = []
    for name, options, want_order in [('ffmpeg_empty_first_partition', [], 7),
                                      ('rfc_nonempty_first_partition', ['-max_partition_order', 6], 6)]:
        path = tmp / (name + '.flac')
        command([ref, '-v', 'error', '-f', 's16le', '-ar', 44100, '-ac', 1, '-i', 'pipe:0',
                 '-c:a', 'flac', '-compression_level', 8, '-lpc_type', 'levinson', '-min_prediction_order', 32,
                 '-max_prediction_order', 32, '-frame_size', count, *options, path], input=pcm)
        stream = path.read_bytes()
        stock = command([ref, '-v', 'error', '-xerror', '-err_detect', 'crccheck+explode', '-i', path,
                         '-c:a', 'pcm_s16le', '-f', 's16le', 'pipe:1'])
        assert stock == pcm
        if cli:
            assert cli_pcm(cli, stream) == pcm
        params, start = stream_info(lib, stream)
        metadata_bytes = start
        packets = json.loads(command([probe, '-v', 'error', '-show_packets', '-show_entries',
                                      'packet=pos,size', '-of', 'json', path]))['packets']
        assert len(packets) == cycles
        traces = []
        for index, row in enumerate(packets):
            n = int(row['size'])
            assert start == int(row['pos'])
            packet = stream[start:start + n]
            fields, first = header(lib, packet, params)
            assert fields[0] == count
            trace = lpc32_layout(packet, first, count)
            assert trace['partition_order'] == want_order
            want = pcm[2 * count * index:2 * count * (index + 1)]
            assert decode(stream[start:], params, len(want))[0] == (len(packet), want)
            traces.append(trace)
            if want_order == 7 and index == 0:
                extension = packet, first, trace
            start += n
        assert start == len(stream)
        cases.append({'name': name, 'metadata_bytes': metadata_bytes, 'decoded_pcm_bytes': len(stock), 'frames': traces})

    packet, first, trace = extension
    # Recode just the empty first partition as escape-width=5, leaving its zero
    # values and every subsequent residual untouched. Repack zero padding/CRC.
    start = trace['first_parameter_bit']
    bitstream = ''.join(f'{b:08b}' for b in packet[:-2])[:trace['subframe_end_bit']]
    escaped_bits = bitstream[:start] + '111100101' + bitstream[trace['second_parameter_bit']:]
    padded = escaped_bits + '0' * (-len(escaped_bits) % 8)
    escaped = footer(int(padded, 2).to_bytes(len(padded) // 8, 'big'))
    layout = lpc32_layout(escaped, first, count)
    assert layout['first_residual_count'] == 0 and layout['second_parameter_bit'] == start + 9
    assert decode(escaped, (1, 44100, 16, count), count * 2)[0] == (len(escaped), pcm[:count * 2])
    path = tmp / 'escaped-first-partition.flac'
    path.write_bytes(stream_for(escaped, count, 1))
    assert oracle_pcm(ref, path) == pcm[:count * 2]
    if cli:
        assert cli_pcm(cli, path.read_bytes()) == pcm[:count * 2]

    # Replace only the four partition-order bits; the first partition would
    # have 16 positions for 32 warm-ups. A second frame has a 4095 block, which
    # cannot divide into 128 partitions. Both variants have valid CRCs.
    at = trace['partition_order_bit']
    bad_bits = bitstream[:at] + '1000' + bitstream[at + 4:]
    bad_bits += '0' * (-len(bad_bits) % 8)
    too_small = footer(int(bad_bits, 2).to_bytes(len(bad_bits) // 8, 'big'))
    h = packet[:2] + bytes([0x70 | (packet[2] & 15), packet[3], 0]) + (count - 2).to_bytes(2, 'big')
    indivisible = footer(h + bytes([crc(h, 8, 7)]) + packet[first:-2])
    bad = {'lpc32-smaller-than-predictor': (too_small, count), 'lpc32-indivisible': (indivisible, count - 1)}
    streams = {}
    for name, (bad_packet, block) in bad.items():
        assert decode(bad_packet, (1, 44100, 16, count), count * 2)[0] is None
        streams[name] = stream_for(bad_packet, block, 1)
    refused = corrupt_files(ref, cli, tmp, streams)
    for item in refused.values():
        assert item['ffmpeg_pcm_bytes'] == 0
    return {'source_samples': count * cycles, 'pcm_rule': '(i * 33 % 20000) - 10000',
            'ffmpeg_version': RELEASE, 'ffmpeg_encoder': 'LPC Levinson, order 32, compression level 8, block 4096, mono 44100 Hz',
            'extension': 'FFmpeg accepts partition size equal to predictor order; RFC 9639 section 9.2.7 requires strictly larger.',
            'encoded_cases': cases, 'empty_escape_control': layout, 'malformed_controls': refused}


def corrupt_files(reference, cli, tmp, cases):
    result = {}
    for name, stream in cases.items():
        path = tmp / (name + '.flac')
        path.write_bytes(stream)
        probe = subprocess.run([reference, '-v','error','-xerror','-err_detect','crccheck+explode',
                                '-f','flac','-i',path,'-c:a','pcm_s16le','-f','s16le','pipe:1'],capture_output=True)
        result[name] = {'ffmpeg_exit_code':probe.returncode, 'ffmpeg_pcm_bytes':len(probe.stdout)}
        if cli:
            converted = subprocess.run([cli,'-f','flac','-i','-','-f','s16le','-'],input=stream,capture_output=True)
            assert converted.returncode and not converted.stdout, name
            result[name]['vive_refused_without_output'] = True
    return result


def unsupported_files(lib, reference, probe, cli, tmp):
    kinds = [('24-bit-mono', 1, 24, ['-sample_fmt', 's32', '-bits_per_raw_sample', '24']),
             ('three-channels', 3, 16, ['-channel_layout', '3.0'])]
    result = []
    for name, channels, depth, flags in kinds:
        path = tmp / (name + '.flac')
        command([reference, '-v', 'error', '-f', 's16le', '-ar', 44100, '-ac', channels,
                 '-i', 'pipe:0', '-c:a', 'flac', *flags, '-f', 'flac', path], input=bytes(64 * channels * 2))
        actual = json.loads(command([probe, '-v', 'error', '-show_entries', 'stream=channels,bits_per_raw_sample',
                                     '-of', 'json', path]))['streams'][0]
        assert (actual['channels'], int(actual['bits_per_raw_sample'])) == (channels, depth)
        stream = path.read_bytes()
        info, offset = C.create_string_buffer(b'\xA5' * 16, 16), WORD(SENTINEL)
        assert not lib.vive_flac_stream_info(stream, len(stream), info, 16, C.byref(offset))
        assert info.raw == b'\xA5' * 16 and offset.value == SENTINEL
        if cli:
            run = subprocess.run([cli, '-f', 'flac', '-i', '-', '-f', 's16le', '-'], input=stream, capture_output=True)
            assert run.returncode and not run.stdout, name
        result.append(name)
    return result



def build_test_cli(compiler, cc, out, sanitize=False, hook=None):
    out.mkdir()
    wrapper = out / 'test-cc'
    flags = ['-fsanitize=address,undefined', '-fno-sanitize-recover=all', '-fno-omit-frame-pointer'] if sanitize else []
    wrapper.write_text('#!' + sys.executable + '\nimport os, sys\n'
                       f'cc, args, hook = {cc!r}, sys.argv[1:], {str(hook) if hook else None!r}\n'
                       'if hook and any(arg.endswith("/flac_frame.c") for arg in args):\n'
                       '    args = ["-include", hook, *args]\n'
                       f'os.execvp(cc, [cc, *{flags!r}, *args])\n')
    wrapper.chmod(0o755)
    command([sys.executable, HERE / 'build.py', '--audio-only', '--native-c', compiler,
             '--cc', wrapper, '--out', out])
    return out / 'vive-ffmpeg'


def cli_failures(cli, compiler, cc, tmp, prefixes, max_allocations, sanitize):
    def reject(args, stream=b'', env=None):
        failure = subprocess.run(args, input=stream, env=env, capture_output=True)
        assert failure.returncode and not failure.stdout, args
        return failure.stderr

    pipe = [cli, '-f', 'flac', '-i', '-', '-f', 's16le', '-']
    for short in prefixes:
        reject(pipe, short)
    reject(pipe)
    reject(pipe, b'fLaC\x80\0\0\x22')
    reject([cli, '-f', 'flac', '-i', tmp / 'missing-input.flac', '-f', 's16le', '-'])
    keep = tmp / 'existing.pcm'
    keep.write_bytes(b'keep')
    reject([cli, '-f', 'flac', '-i', tmp / 'lpc12.flac', '-f', 's16le', keep])
    assert keep.read_bytes() == b'keep'

    # Rebuild the ordinary audio CLI, instrumenting only the checked frame
    # translation unit. A marker ties each failed allocation to Vive's owner.
    hook = tmp / 'deny-owner.h'
    hook.write_text('#include <stdlib.h>\n#include <stdio.h>\n'
                    'static void *probe_calloc(size_t n, size_t size) {\n'
                    '  static unsigned calls; const char *v = getenv("FLAC_DENY");\n'
                    '  if (v && ++calls == strtoul(v, NULL, 10)) {\n'
                    '    fprintf(stderr, "FLAC owner denial %u\\n", calls); return NULL; }\n'
                    '  return calloc(n, size);\n}\n#define VV_CALLOC probe_calloc\n')
    probe = build_test_cli(compiler, cc, tmp / 'denial-cli', sanitize=sanitize, hook=hook)
    packet = (tmp / 'lpc12.flac').read_bytes()
    fault = [probe, *pipe[1:]]
    assert command(fault, input=packet) == cli_pcm(cli, packet)
    for attempt in range(1, max_allocations + 1):
        log = reject(fault, packet, {**os.environ, 'FLAC_DENY': str(attempt)})
        assert f'FLAC owner denial {attempt}\n'.encode() in log, log
    return {'all_proper_frame_prefixes_rejected': len(prefixes),
            'input_output_refusals': ['empty-pipe', 'incomplete-streaminfo', 'missing-input', 'existing-output'],
            'real_frame_allocator_denials': list(range(1, max_allocations + 1))}

# Each native call has already been compared to FFmpeg, a known vector, or an
# expected refusal. Replay its original input, output capacity and allocation
# denial in the checked interpreter without importing any generated C.
LEAN_REFERENCE = '''import Vive.Values.Run

open Vive.Values

def main (args : List String) : IO Unit := do
  let [source, corpus] := args | throw (IO.userError "expected source and corpus paths")
  let program ← IO.ofExcept (check (← readProgram source))
  let dir : System.FilePath := corpus
  for line in (← IO.FS.readFile (dir / "manifest")).splitOn "\\n" do
    if line.isEmpty then continue
    let some [i, ch, rate, bps, maxBlock, cap, deny, consumed] :=
      (line.splitOn " ").mapM String.toNat? | throw (IO.userError s!"invalid case {line}")
    let src ← IO.FS.readBinFile (dir / s!"{i}.frame")
    let pcm ← IO.FS.readBinFile (dir / s!"{i}.pcm")
    let blank := ByteArray.mk (Array.replicate cap (165 : UInt8))
    let input := [.bytes src, .mutbytes blank, .word ch.toUInt64, .word rate.toUInt64,
                  .word bps.toUInt64, .word maxBlock.toUInt64]
    let policy : RunPolicy := {denyAttempt := if deny == 0 then none else some (deny - 1)}
    let (r, views) ← IO.ofExcept (runHostObserved program "flac_frame" input 30000000 policy)
    let words := if consumed == 0 then [] else
      [("pcmBytes", pcm.size.toUInt64), ("consumedBytes", consumed.toUInt64)]
    let dst := pcm.data ++ Array.replicate (cap - pcm.size) (165 : UInt8)
    unless r.ok == (consumed != 0) && r.outputs == words && r.word.isNone && r.fault.isNone &&
           r.elementsHeld == 0 && r.ownersCreated == r.ownersReleased.size &&
           views.map ByteArray.data == #[src.data, dst] do
      throw (IO.userError s!"FLAC reference case {i}: {repr r}")
'''


def checked_reference(lake, tmp, calls):
    src = tmp / 'Reference.lean'
    directory = tmp / 'lean-corpus'
    directory.mkdir()
    src.write_text(LEAN_REFERENCE)
    rows = []
    for index, (packet, params, cap, deny, result) in enumerate(calls):
        consumed, pcm = result if result is not None else (0, b'')
        (directory / f'{index}.frame').write_bytes(packet)
        (directory / f'{index}.pcm').write_bytes(pcm)
        rows.append(' '.join(map(str, (index, *params, cap, deny, consumed))))
    (directory / 'manifest').write_text('\n'.join(rows) + '\n')
    subprocess.run([lake, 'env', 'lean', '--run', src, HERE / 'flac.vive', directory],
                   cwd=ROOT / 'core', check=True, env={**os.environ, 'PATH': str(lake.parent) + os.pathsep + os.environ['PATH']})
    admitted = sum(result is not None for _, _, _, _, result in calls)
    return {'calls': len(calls), 'admitted': admitted, 'refused': len(calls) - admitted,
            'allocator_denials': sum(deny != 0 for _, _, _, deny, _ in calls),
            'named_results_match': True, 'destination_matches': True, 'owners_released': True}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--native-c', type=Path, default=ROOT / 'core/.lake/build/bin/nativeC')
    p.add_argument('--reference', type=Path, help='Pinned FFmpeg 8.1.1 executable with FLAC and a sibling ffprobe.')
    hosts = p.add_mutually_exclusive_group()
    hosts.add_argument('--cli', type=Path, help='Vive standalone media executable for complete-file comparisons.')
    hosts.add_argument('--sanitize', action='store_true', help='Rebuild the standalone CLI and its denial probe under ASan/UBSan.')
    p.add_argument('--lake', type=Path, help='Also replay the packet corpus in the checked Lean interpreter.')
    p.add_argument('--report', type=Path)
    args = p.parse_args()
    if (args.cli or args.sanitize) and not args.reference:
        p.error('complete-file checks require --reference')
    with tempfile.TemporaryDirectory(prefix='vive-flac-frames-') as directory:
        tmp = Path(directory)
        compiler, cc = args.native_c.resolve(), os.environ.get('CC', 'cc')
        cli = args.cli
        if args.sanitize:
            os.environ['ASAN_OPTIONS'] = f'halt_on_error=1:log_path={tmp}/asan'
            os.environ['UBSAN_OPTIONS'] = f'halt_on_error=1:log_path={tmp}/ubsan'
            cli = build_test_cli(compiler, cc, tmp / 'sanitized-cli', sanitize=True)
        lib = library(compiler, cc, tmp)
        calls = []

        def decode(src, params, cap, deny=0):
            result, attempts = frame(lib, src, params, cap, deny)
            if args.lake:
                calls.append((bytes(src), params, cap, deny, result))
            return result, attempts

        notes, rejected, prefixes = vectors(lib, decode)
        raw_cases = []
        for name, container, pcm in notes:
            params, at = stream_info(lib, container)
            fields, _ = header(lib, container[at:], params)
            raw_cases.append({'name': name, 'channels': params[0], 'frame_samples': fields[0],
                              'channel_assignment': fields[1], 'packet_bytes': len(container) - at, 'pcm_bytes': len(pcm)})
        report = {'ffmpeg_release': RELEASE, 'ffmpeg_revision': REVISION,
                  'profile': 'Native FLAC, 16-bit mono or stereo, interleaved S16LE output',
                  'frame_result_words': [{'name': 'pcmBytes', 'value': 'output PCM bytes'},
                                         {'name': 'consumedBytes', 'value': 'source bytes consumed'}],
                  'refused_frame_preserves': ['destination bytes', 'pcmBytes sentinel', 'consumedBytes sentinel'],
                  'raw_frame_vectors': raw_cases, 'refused_without_output': list(rejected),
                  'proper_frame_prefixes_tested': len(prefixes), 'short_destination_bytes_tested': [0, 1, 67],
                  'standalone_cli_checked': bool(cli), 'encoded_streams': []}
        if args.reference:
            ref = args.reference.resolve()
            probe = ref.with_name('ffprobe')
            assert command([ref, '-version']).decode().splitlines()[0].startswith(f'ffmpeg version {RELEASE} ')
            encodes, allocations = differential(lib, decode, ref, probe, cli, tmp, notes)
            report['allocator_sweep_channels_and_attempts'] = allocations
            report['malformed_native_files'] = corrupt_files(ref, cli, tmp, rejected)
            report['unsupported_ffmpeg_streams'] = unsupported_files(lib, ref, probe, cli, tmp)
            boundary = lpc32_files(lib, decode, ref, probe, cli, tmp)
            for case in boundary['encoded_cases']:
                encodes.append({'name': case['name'], 'compression_level': 8, 'channels': 1, 'rate': 44100,
                                'frames': len(case['frames']), 'assignments': [0], 'first_subframe_types': ['lpc'],
                                'metadata_bytes': case['metadata_bytes'], 'pcm_bytes': case['decoded_pcm_bytes']})
            report['encoded_streams'] = encodes
            report['ffmpeg_encoded_frame_count'] = sum(x['frames'] for x in encodes)
            report['ffmpeg_encoded_pcm_bytes'] = sum(x['pcm_bytes'] for x in encodes)
            report['lpc32_partition_boundary'] = boundary
            if cli:
                maximum = max(n for _, n in allocations)
                report['cli_io_and_failures'] = cli_failures(cli, compiler, cc, tmp, prefixes, maximum, args.sanitize)
            if args.sanitize:
                logs = list(tmp.glob('asan.*')) + list(tmp.glob('ubsan.*'))
                assert not logs, [f.read_text() for f in logs]
                report['standalone_sanitizers'] = ['address', 'undefined']
        if args.lake:
            report['lean_reference'] = checked_reference(args.lake.resolve(), tmp, calls)
    if args.report:
        args.report.write_text(json.dumps(report, indent=2) + '\n')
    print(f"{len(notes)} RFC/assignment/maximum-block vectors, {len(rejected)} corruption classes, "
          f"every proper frame prefix and short destination refused cleanly; "
          f"{len(report['encoded_streams'])} actual FFmpeg encoded streams compared.")


if __name__ == '__main__':
    main()
