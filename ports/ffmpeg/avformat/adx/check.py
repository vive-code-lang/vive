"""Compare the registered CRI demuxer with the pinned stock FFmpeg build."""
import argparse
from collections import Counter
import json
import os
from pathlib import Path
import re
import shutil
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
FFMPEG = HERE.parents[1]
ROOT = FFMPEG.parents[1]
sys.path.insert(0, str(FFMPEG))
from avformat.adx.build import ROOTS, library
from mpaudio.parser.ahx_check import fixtures as ahx_fixtures, grade as ahx_grade
from mpaudio.spectral_registered_check import compile_command
from upstream.native_probe import relink


def programs(stock, candidate, work, native, runtime, emitted):
    link = work/'link'
    cc = next(row[3:] for row in (stock/'ffbuild/config.mak').read_text().splitlines() if row.startswith('CC='))
    if emitted:
        link.mkdir(exist_ok=True)
        for name in ('vive_adx_demux.h', 'adx_demux.h'):
            shutil.copyfile(HERE/name, link/name)
        objects = []
        for name in ROOTS:
            obj = link/(name+'.o')
            subprocess.run([cc, '-std=c11', '-O2', '-fPIC', '-I', runtime, '-include', link/'vive_adx_demux.h',
                            '-c', emitted/(name+'.c'), '-o', obj], check=True)
            objects.append(obj)
        archive = link/'libvive_adx_demux.a'
        subprocess.run(['ar', 'rcs', archive, *objects], check=True)
    else:
        archive = library(link, native, cc, runtime)
    relative = 'libavformat/adxdec.c'
    upstream = stock/'src'/relative
    source = work/relative
    source.parent.mkdir(exist_ok=True)
    shutil.copyfile(candidate/'src'/relative, source)
    subprocess.run(['git', 'apply', '--include='+relative, HERE/'ffmpeg.patch'], cwd=work,
                   env=os.environ | {'GIT_CEILING_DIRECTORIES': str(work.parent)}, check=True)
    for arm, base, extras, build in [('stock', upstream, (), stock), ('checked', source, (archive,), candidate)]:
        flags = ['-I', link, '-I', HERE, '-I', build/'src/libavformat']
        if arm == 'checked':
            flags += ['-DCONFIG_LIBVIVE_ADX_DEMUX=1']
        for observer in ([True] if arm == 'stock' else [False, True]):
            name = arm + ('-trace' if observer else '-ffprobe')
            c, obj = work/(name+'.c'), work/(name+'.o')
            text = base.read_text()
            if observer:
                start = text.index('} ADXDemuxerContext;') + len('} ADXDemuxerContext;')
                text = text[:start] + '\n#include "observe.h"\n' + text[start:] + '\n#include "observe.c"\n'
            c.write_text(text)
            command, original = compile_command(build, relative)
            command[command.index(original)] = c
            command[command.index('-o')+1] = obj
            if '-MF' in command:
                command[command.index('-MF')+1] = obj.with_suffix('.d')
            subprocess.run([command[0], *flags, *command[1:]], cwd=build, check=True)
            relink(build, obj, work/name, extras, probe=observer, program='ffprobe')
            if not observer:
                public = work/'public'
                public.mkdir(exist_ok=True)
                shutil.copy2(work/name, public/'ffprobe')
                relink(build, obj, public/'ffmpeg', extras, program='ffmpeg')


def inputs(stock, directory):
    directory.mkdir(exist_ok=True)
    cases = {p.stem: p for _, p in ahx_fixtures(stock, directory)}
    for channels, rate in [(1, 44100), (2, 32000)]:
        samples = [((i*1031 + j*1729) % 65536) - 32768 for i in range(32*260+3) for j in range(channels)]
        pcm = struct.pack('<%dh' % len(samples), *samples)
        path = directory/f'{channels}ch-{rate}.adx'
        subprocess.run([stock, '-v', 'error', '-y', '-f', 's16le', '-ar', str(rate), '-ac', str(channels),
                        '-i', 'pipe:0', '-c:a', 'adpcm_adx', '-f', 'adx', path], input=pcm, check=True)
        cases[path.stem] = path
    stream = (directory/'2ch-32000.adx').read_bytes()
    header_size = struct.unpack_from('>H', stream, 2)[0] + 4
    header, payload = stream[:header_size], stream[header_size:]
    def save(name, data):
        path = directory/(name+'.adx')
        path.write_bytes(data)
        cases[name] = path
    for name, data in [('header-only', header), ('short-block', header+payload[:35]),
                       ('whole-block', header+payload[:36]), ('trim-7', header+payload[:79]),
                       ('full-packet', header+payload[:36*128]), ('bad-magic', b'\x80\x01'+stream[2:]),
                       ('tiny-extra', b'\x80\0\0\x04'+stream[4:]), ('truncated-extra', stream[:20]),
                       ('oversize-extra', b'\x80\0\xff\xff'+stream[4:]), ('short-magic', b'\x80')]:
        save(name, data)
    for name, encoding, channels, rate in [('unknown-encoding', 5, 2, 44100), ('no-channels', 3, 0, 7000),
                                          ('zero-rate', 3, 1, 0), ('signed-rate', 16, 2, 0x80000001),
                                          ('large-rate', 3, 255, 0x7fffffff)]:
        sample = bytearray(header+payload[:79])
        sample[4], sample[7] = encoding, channels
        struct.pack_into('>I', sample, 8, rate)
        save(name, sample)
    return cases


def compare(bins, args, work, label, data=None):
    results = [subprocess.run([exe, *args], input=data, capture_output=True) for exe in bins]
    values = [(r.returncode, r.stdout, re.sub(rb' @ 0x[0-9a-fA-F]+', b' @ pointer', r.stderr)) for r in results]
    if values[0] != values[1]:
        for arm, (status, out, err) in zip(('stock', 'checked'), values):
            (work/(label+'-'+arm+'.stdout')).write_bytes(out)
            (work/(label+'-'+arm+'.stderr')).write_bytes(err)
        raise AssertionError((label, [r.returncode for r in results]))
    return values[0]


def grade(stock, work, media_ffmpeg):
    media = inputs(media_ffmpeg, work/'fixtures')
    traces = (work/'stock-trace', work/'checked-trace')
    probes = (stock/'ffprobe', work/'checked-ffprobe')
    rc, scores, _ = compare(traces, ['probe'], work, 'probe')
    assert rc == 0
    hist = Counter(int(line.split()[-1]) for line in scores.splitlines())
    assert set(hist) == {0, 75}
    rows, returns, operations = [], Counter(), Counter()
    for name, path in media.items():
        modes = [('seekable', 1, 4096, 4096, -1, '-', 1024, 0), ('pipe', 0, 39, 17, -1, '-', 64, 0)]
        if name in ('2ch-32000', 'coded-22050-declared-22050', 'trim-7'):
            modes += [('seek-error', 2, 2, 2, -1, '-', 1024, 0), ('pipe-rewind-error', 0, 2, 2, -1, '-', 1024, 0),
                      ('short-extra-error', 1, 3, 2, 23, '-', 1024, 0), ('read-error', 1, 3, 2, 36, '-', 1024, 0),
                      ('partial-error', 1, 19, 7, 111, '-', 63, 0), ('new-stream-failure', 1, 256, 256, -1, 'stream', 1024, 0),
                      ('extra-allocation', 1, 256, 256, -1, 'extra', 1024, 0), ('packet-allocation', 1, 256, 256, -1, 'packet', 1024, 0),
                      ('early-pos', 1, 256, 256, -1, '-', 63, 1)]
        for mode, *options in modes:
            label = name+'-'+mode
            rc, out, _ = compare(traces, [path, *map(str, options)], work, label)
            assert rc == 0, label
            lines = out.decode().splitlines()
            head = next(line for line in lines if line.startswith('header '))
            packets = [line for line in lines if line.startswith('packet ')]
            operations.update(line.split()[0] for line in lines if line.startswith(('get ', 'partial ', 'trim ', 'read ', 'io-seek ', 'extra ')))
            if mode == 'new-stream-failure':
                assert head.startswith('header -12 0 '), (label,head)
            if mode == 'extra-allocation':
                assert head.startswith('header -12 1 '), (label,head)
            if mode == 'packet-allocation':
                assert packets[0].startswith('packet -12 '), (label,packets)
            if name == 'trim-7' and mode == 'seekable':
                assert 'trim 79 72 2' in lines and packets[0].startswith('packet 0 72 0 0 36 0 '), (label,packets)
            if name == 'short-block' and mode == 'seekable':
                assert packets[0].startswith('packet -1094995529 35 2 '), (label,packets)
            rows.append({'case': label, 'header': head, 'stream': next((line for line in lines if line.startswith('stream ')), None),
                         'packets': len(packets), 'first': packets[:1], 'last': packets[-1:]})
        for mode, flags, pipe in [('file', ['-f', 'adx'], False), ('pipe', ['-f', 'adx'], True),
                ('seek', ['-f', 'adx', '-read_intervals', '0.03%+#3'], False)]:
            label = name+'-'+mode+'-ffprobe'
            rc, out, _ = compare(probes, ['-v', 'warning', *flags, '-show_packets', '-show_streams', '-show_format',
                                          '-show_data_hash', 'sha256', '-of', 'json', '-i', 'pipe:0' if pipe else path],
                                 work, label, data=path.read_bytes() if pipe else None)
            returns[rc] += 1
            packets = len(json.loads(out).get('packets', [])) if rc == 0 else None
            rows.append({'case': label, 'exit': rc, 'packets': packets})
    pcm = {}
    if '#define CONFIG_ADPCM_ADX_DECODER 1' in (stock/'config_components.h').read_text():
        for name in ('1ch-44100', '2ch-32000'):
            path = media[name]
            for origin in ('file', 'pipe'):
                pipe = origin == 'pipe'
                args = ['-v', 'error', '-f', 'adx', '-i', 'pipe:0' if pipe else path, '-c:a', 'pcm_s16le', '-f', 's16le', 'pipe:1']
                label = name+'-'+origin+'-pcm'
                rc, decoded, _ = compare((stock/'ffmpeg',work/'public/ffmpeg'), args, work, label, path.read_bytes() if pipe else None)
                assert rc == 0 and any(decoded), label
                pcm[label] = len(decoded)
    result = {'fixtures': len(media), 'adx_pcm_bytes': pcm, 'probe_scores': dict(hist), 'avio_comparisons': sum('header' in row for row in rows),
              'ffprobe_exits': dict(returns), 'io_calls': dict(operations), 'rows': rows}
    (work/'comparison.json').write_text(json.dumps(result,indent=2) + '\n')
    print({k:v for k,v in result.items() if k != 'rows'})


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--stock', type=Path, required=True)
    p.add_argument('--work', type=Path, required=True)
    p.add_argument('--checked-base', type=Path, help='overlay the registered callbacks on an existing checked FFmpeg build')
    p.add_argument('--media-ffmpeg', type=Path, help='fixture encoder when the test build omits the ADX encoder')
    p.add_argument('--emitted', type=Path, help='compile these previously emitted roots on another architecture')
    p.add_argument('--runtime', type=Path, default=ROOT/'core/runtime')
    p.add_argument('--native', type=Path, default=ROOT/'core/.lake/build/bin/nativeC')
    args = p.parse_args()
    work, stock = args.work.resolve(), args.stock.resolve()
    work.mkdir(parents=True, exist_ok=True)
    candidate = args.checked_base.resolve() if args.checked_base else stock
    programs(stock, candidate, work, args.native.resolve(), args.runtime.resolve(), args.emitted and args.emitted.resolve())
    grade(stock, work, args.media_ffmpeg.resolve() if args.media_ffmpeg else stock/'ffmpeg')
    if '#define CONFIG_AHX_DECODER 1' in (candidate/'config_components.h').read_text():
        ahx_grade(stock/'ffmpeg', work/'public/ffmpeg', work/'ahx-pcm')


if __name__ == '__main__':
    main()
