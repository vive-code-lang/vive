"""Compare registered ADU and MP3on4 packets, lifecycle and PCM against pinned FFmpeg."""
import argparse
from collections import Counter
from pathlib import Path
import shlex
import shutil
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from ports.ffmpeg.mpaudio.adu.build import objects
from ports.ffmpeg.mpaudio.spectral_registered_check import compile_command

FLUSH = 0xffffffff
DENY = FLUSH - 1
# Per-member left-to-right channel counts in ISO/IEC 14496-3 channel configurations.
MEMBERS = [(), (1,), (2,), (1, 2), (1, 2, 1), (1, 2, 2), (1, 2, 2, 1), (1, 2, 2, 2, 1)]
PLANES = [(), (0,), (0,), (2, 0), (2, 0, 3), (2, 0, 3), (2, 0, 4, 3), (2, 0, 6, 4, 3)]


def packets(path):
    """Convert physical Layer III frames into self-contained ADUs using the bit reservoir."""
    data = path.read_bytes()
    at, reservoir, result = 0, bytearray(), []
    while at + 4 <= len(data):
        head = int.from_bytes(data[at:at + 4], 'big')
        assert head >> 21 == 2047 and (head >> 17 & 3) == 1, (path, at)
        version, index = head >> 19 & 3, head >> 12 & 15
        rate = (44100, 48000, 32000)[head >> 10 & 3] >> {3: 0, 2: 1, 0: 2}[version]
        bitrates = ((0, 32, 40, 48, 56, 64, 80, 96, 112, 128, 160, 192, 224, 256, 320)
                    if version == 3 else (0, 8, 16, 24, 32, 40, 48, 56, 64, 80, 96, 112, 128, 144, 160))
        size = (144000 if version == 3 else 72000) * bitrates[index] // rate + (head >> 9 & 1)
        frame = data[at:at + size]
        assert len(frame) == size and size, (path, at)
        crc = 0 if head >> 16 & 1 else 2
        mono = (head >> 6 & 3) == 3
        side = (17 if mono else 32) if version == 3 else (9 if mono else 17)
        start = 4 + crc
        back = int.from_bytes(frame[start:start+2], 'big') >> (7 if version == 3 else 8)
        assert back <= len(reservoir)
        payload = frame[start+side:]
        adu = (head & 0x1fffff).to_bytes(4, 'big') + frame[4:start+side]
        if back:
            adu += reservoir[-back:]
        result.append((frame, adu + payload))
        reservoir.extend(payload)
        at += size
    return result


def bits(*fields):
    data = ''.join(f'{word:0{width}b}' for word, width in fields)
    data += '0' * (-len(data) % 8)
    return int(data, 2).to_bytes(len(data)//8, 'big')


def asc(cfg, index=4):
    return bits((29, 5), (index, 4), (cfg, 4))


def member(adu, declared=None):
    head = ((len(adu) if declared is None else declared) << 20) | (int.from_bytes(adu[:4], 'big') & 0xfffff)
    return head.to_bytes(4, 'big') + adu[4:]


def link(build, exe, cc, extra, sanitizer, main='probe.c'):
    config = dict(line.split('=', 1) for line in (build/'ffbuild/config.mak').read_text().splitlines()
                  if line.startswith(('EXTRALIBS-', 'LDFLAGS=')))
    names = ['avcodec']
    if (build/'libswresample/libswresample.a').is_file():
        names.append('swresample')
    names.append('avutil')
    libs = [build/f'lib{name}/lib{name}.a' for name in names]
    flags = [x for key in names for x in shlex.split(config['EXTRALIBS-'+key])]
    paths = [arg for arg in shlex.split(config['LDFLAGS']) if arg.startswith('-L')]
    subprocess.run([cc, *sanitizer, *paths, '-I', build, '-I', build/'src', HERE/main, *extra, *libs,
                    *flags, '-o', exe], check=True)


def isolated(build, work, native, emitted, runtime, cc, sanitizer):
    """Replace just the ADU registrations in the stock numeric translation units."""
    src = (build/'src/libavcodec').resolve()
    template = (src/'mpegaudiodec_template.c').read_text()
    first = template.index('#if CONFIG_MP3ADU_DECODER || CONFIG_MP3ADUFLOAT_DECODER\nstatic int decode_frame_adu')
    marker = '#endif /* CONFIG_MP3ON4_DECODER || CONFIG_MP3ON4FLOAT_DECODER */'
    last = template.index(marker, first) + len(marker)
    traced = work/'adu-template.c'
    traced.write_text(template[:first] + '#include "vive_mpa_adu_adapter.h"\n' + template[last:])
    extra = objects(work, native, cc, runtime, emitted=emitted, cflags=sanitizer)
    inc = work/'include'
    shutil.copyfile(HERE.parent/'header/fields.h', inc/'vive_mpa_header_fields.h')
    shutil.copyfile(HERE.parent/'adapter_vive.h', inc/'vive_mpaudio.h')
    for kind in ('float', 'fixed'):
        name = 'mpegaudiodec_' + kind
        generated, obj = work/(name+'.c'), work/(name+'.o')
        generated.write_text((src/(name+'.c')).read_text().replace('"mpegaudiodec_template.c"', f'"{traced}"'))
        cmd, original = compile_command(build, 'libavcodec/'+name+'.c')
        cmd[cmd.index(original)] = generated
        cmd[cmd.index('-o')+1] = obj
        if '-MF' in cmd:
            cmd[cmd.index('-MF')+1] = work/(name+'.d')
        subprocess.run([cmd[0], '-I', src, '-I', inc, *cmd[1:], *sanitizer], cwd=build, check=True)
        extra.insert(0, obj)
    return extra


def grade(args):
    build, work = args.stock.resolve(), args.work.resolve()
    work.mkdir(exist_ok=True, parents=True)
    san = ['-fsanitize=address,undefined', '-fno-sanitize-recover=all'] if args.sanitize else []
    link(build, work/'reference', args.cc, [], san)
    if args.checked:
        checked = args.checked.resolve()
        extra = []
    else:
        checked = build
        extra = isolated(build, work, args.native, args.emitted, args.runtime, args.cc, san)
    link(checked, work/'checked', args.cc, extra, san)
    link(checked, work/'asc', args.cc, extra, san, main='asc.c')
    subprocess.run([work/'asc'], check=True)

    counts = Counter()

    def run(exe, codec, direct, packed, rate, cfg, sequence, alloc_limit=0):
        wire, pcm = work/'packets.bin', work/'output.pcm'
        with wire.open('wb') as f:
            for packet in sequence:
                if isinstance(packet, int):
                    f.write(struct.pack('<I', packet))
                else:
                    f.write(struct.pack('<I', len(packet)) + packet)
        options = [str(alloc_limit)] if alloc_limit else []
        result = subprocess.run([exe, codec, str(direct), str(rate), str(packed), cfg.hex(), wire, pcm, *options],
                                capture_output=True, check=True)
        return result.stdout, result.stderr, pcm.read_bytes()

    def compare(codec, sequence, *, direct=1, packed=0, rate=44100, cfg=b'', expect=None, alloc_limit=0):
        params = codec, direct, packed, rate, cfg, sequence, alloc_limit
        expected = run(work/'reference', *params)
        actual = run(work/'checked', *params)
        assert expected == actual, (params[:5], expected[0:2], actual[0:2],
                                    len(expected[2]), len(actual[2]))
        if expect is not None:
            assert expect in actual[0] or expect in actual[1], (params[:5], actual[:2])
        counts['sessions'] += 1
        counts['packets'] += actual[0].count(b'packet ')
        counts['frames'] += actual[0].count(b'frame ')
        counts['pcm_bytes'] += len(actual[2])
        return actual

    corpus = {p.stem: packets(p) for p in sorted(args.samples.glob('mpeg*.mp3'))}
    assert len(corpus) >= 7, args.samples
    mono = [p[1] for p in corpus['mpeg1-mono']]
    stereo = [p[1] for p in corpus['mpeg1-stereo-vbr']]
    for fixed in (True, False):
        suffix = '' if fixed else 'float'
        adu, on4 = 'mp3adu'+suffix, 'mp3on4'+suffix
        for name, stream in corpus.items():
            physical, adus = zip(*stream)
            for direct in (0, 1):
                for packed in (0, 1):
                    pcm = compare(adu, adus, direct=direct, packed=packed, expect=b'frame ')[2]
                    original = run(work/'reference', 'mp3'+suffix, direct, packed, 44100, b'', physical)
                    assert original[2] == pcm and any(pcm), (name, suffix, direct, packed)
        for cfg in range(1, 8):
            # Each member starts at a different frame so swapped planes cannot pass by coincidence.
            rows = [[(mono if channels == 1 else stereo)[1+i+j] for j in range(5)]
                    for i, channels in enumerate(MEMBERS[cfg])]
            groups = [b''.join(member(packet) for packet in step) for step in zip(*rows)]
            expected = [[] for _ in groups]
            for i, row in enumerate(rows):
                pcm = compare(adu, row)[2]
                width = 2 if fixed else 4
                channels = MEMBERS[cfg][i]
                step = 1152 * width
                assert len(pcm) == len(groups) * channels * step
                for j in range(len(groups)):
                    for ch in range(channels):
                        off = (j*channels + ch) * step
                        expected[j].append((PLANES[cfg][i]+ch, pcm[off:off+step]))
            waveform = b''.join(plane for frame in expected for _, plane in sorted(frame))
            for direct in (0, 1):
                for packed in (0, 1):
                    pcm = compare(on4, [*groups, FLUSH, *groups], cfg=asc(cfg),
                                  direct=direct, packed=packed)[2]
                    assert pcm == waveform * 2, (cfg, suffix, direct, packed)
        for version, index, name in [(1, 4, 'mpeg1-joint-crc'), (2, 7, 'mpeg2-joint'), (25, 10, 'mpeg25-joint-crc')]:
            sequence = [member(p[1]) for p in corpus[name]]
            compare(on4, sequence, cfg=asc(2, index), expect=b'frame ')

        one, two = member(mono[1]), member(stereo[2])
        invalid = b'\x00\x00\x00\x00'
        def broken_side(adu, *, switched=False):
            data = bytearray(adu)
            head = int.from_bytes(data[:4], 'big')
            channels = 1 if (head >> 6 & 3) == 3 else 2
            row = (4 + 2*(1 - (head >> 16 & 1)))*8 + (18 if channels == 1 else 20)
            bit, encoded = (row + 33, '100') if switched else (row + 12, '111111111')
            for i, digit in enumerate(encoded, bit):
                mask = 128 >> (i % 8)
                data[i//8] = (data[i//8] & ~mask) | (mask if digit == '1' else 0)
            return bytes(data)
        free = (int.from_bytes(mono[2][:4], 'big') & ~(15 << 12)).to_bytes(4, 'big') + mono[2][4:]
        for direct in (0, 1):
            _, logs, _ = compare(adu, [mono[1], free, broken_side(mono[2]),
                                       broken_side(mono[2], switched=True), mono[3]], direct=direct,
                                 expect=b'Error while decoding MPEG audio frame')
            assert b'big_values too big' in logs and b'invalid block type' in logs
            _, log, pcm = compare(on4, [member(broken_side(mono[1])) + member(broken_side(stereo[2], switched=True)),
                                           member(free) + two, one + two], cfg=asc(3), direct=direct,
                                      expect=b'failed to decode channel 3')
            silence = 1152 * 3 * (2 if fixed else 4)
            assert b'failed to decode channel 1' in log and not any(pcm[:silence]) and any(pcm[silence:])
        compare(on4, [], cfg=asc(7), alloc_limit=65536, expect=b'open -12 ')
        # One valid mono member followed by another leaves this three-channel
        # block incomplete. The second header sits at the clamped wire length.
        # Every representable 12-bit length therefore has an observable outcome.
        layer1 = bytes.fromhex('fff720c0')
        lengths = [member(layer1 + bytes(max(0, min(1792, n)-4)), declared=n) + member(layer1)
                   for n in range(4096)]
        _, logs, _ = compare(on4, lengths, cfg=asc(3))
        assert logs.count(b'Frame size smaller than header size') == 4
        assert logs.count(b'failed to decode all channels') == 4092
        for direct in (0, 1):
            compare(adu, [b'abc', invalid, mono[1]+bytes(1792), DENY, mono[2], FLUSH, mono[1]],
                    direct=direct, expect=b'Packet is too small')
            compare(on4, [DENY, b'abc', b'abc', one[:2], one + invalid, two+two, one+one,
                          one+two+b'extra', FLUSH, one+two], cfg=asc(3), direct=direct,
                    expect=b'Frame size smaller')
        for cfg in (b'', b'\xff', asc(0), asc(8), asc(15), b'\xff\xff',
                    bits((31,5),(4,6),(15,4),(11025,24),(1,4)),
                    bits((31,5),(4,6),(4,4),(1,4),(0,5),(0x414c5300,32),(48000,32),(0,48)),
                    bits((31,5),(4,6),(4,4),(1,4),(0,5),(0x414c5300,32),(0xffffffff,32),(0,48)),
                    bits((5,5),(3,4),(1,4),(13,4),(2,5)), asc(1,14)):
            compare(on4, [one], cfg=cfg)
    return counts


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--stock', type=Path, required=True)
    p.add_argument('--checked', type=Path, help='full provider build; defaults to isolated transport')
    p.add_argument('--samples', type=Path, required=True)
    p.add_argument('--work', type=Path, required=True)
    p.add_argument('--native', type=Path, default=ROOT/'core/.lake/build/bin/nativeC')
    p.add_argument('--emitted', type=Path, help='portable checked C exported on another host')
    p.add_argument('--runtime', type=Path, default=ROOT/'core/runtime')
    p.add_argument('--cc', default='cc')
    p.add_argument('--sanitize', action='store_true')
    print(dict(grade(p.parse_args())))
