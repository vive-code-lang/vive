"""Compare registered MP3 tag parsing with the pinned libavformat and ffprobe."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
import shutil
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
MPA = HERE.parents[1]
ROOT = MPA.parents[2]
sys.path.insert(0, str(ROOT))
from ports.ffmpeg.upstream.native_probe import recipe, relink


def build(args):
    work, stock = args.work, args.stock
    headers = work / 'include'
    headers.mkdir(exist_ok=True)
    for src, dest in [(HERE/'tags.h', 'vive_mpa_demux_tags.h'), (HERE/'api.h', 'vive_mpa_demux_tag_api.h'),
                      (MPA/'header/fields.h', 'vive_mpa_header_fields.h'), (MPA/'adapter_vive.h', 'vive_mpaudio.h')]:
        shutil.copyfile(src, headers/dest)
    worker = args.emitted or work/'vbr.c'
    if not args.emitted:
        source = HERE/'tags.vive'
        with worker.open('w') as out:
            subprocess.run([args.native, 'export', source, 'mpa_demux_vbr_tags', 'vive_mpa_demux_vbr_tags',
                            '--trust-foreign-module', source], stdout=out, check=True)
    obj = work/'vbr.o'
    config = dict(row.split('=', 1) for row in (stock/'ffbuild/config.mak').read_text().splitlines() if '=' in row)
    cc = config['CC']
    subprocess.run([cc, '-std=c11', '-O2', '-fPIC', '-I', args.runtime, '-c', worker, '-o', obj], check=True)
    rel = 'libavformat/mp3dec.c'
    original = (stock/'src'/rel).read_text()
    start = original.index('static void read_xing_toc(')
    end = original.index('static int mp3_read_header(', start)
    candidate = original[:start] + '#include "vive_mpa_demux_tags.h"\n\n' + original[end:]
    for mode, text, extra in [('stock', original, ()), ('checked', candidate, (obj,))]:
        for observer in ([True] if mode == 'stock' else [False, True]):
            name = mode + ('-trace' if observer else '-ffprobe')
            source = work/(name + '.c')
            binary = work/name
            if observer:
                text = text[:start] + '#include "observe_io.h"\n' + text[start:] + '\n#include "observe.c"\n'
            source.write_text(text)
            replacement = binary.with_suffix('.o')
            compile = recipe(stock, Path(config['SRC_PATH'])/rel, 'libavformat/mp3dec.o')
            compile[compile.index('-o') + 1] = replacement
            compile[next(i for i, arg in enumerate(compile) if str(arg).endswith(rel))] = source
            if '-MF' in compile:
                compile[compile.index('-MF') + 1] = replacement.with_suffix('.d')
            subprocess.run([compile[0], '-I', headers, '-I', HERE, '-I', stock/'src/libavformat',
                            *compile[1:]], cwd=stock, check=True)
            relink(stock, replacement, binary, extra, probe=observer, program='ffprobe')


def crc16(data):
    crc = 0
    for byte in data:
        crc ^= byte
        for _ in range(8):
            crc = (crc >> 1) ^ (0xa001 if crc & 1 else 0)
    return crc


def media(work, samples, fate, vbri):
    directory = work/'media'
    directory.mkdir(exist_ok=True)
    cases = {p.stem: p for p in sorted(samples.glob('*.mp3'))}
    cases.update({p.stem: p for p in sorted((fate/'gapless').glob('*.mp3'))})
    if vbri:
        cases['fraunhofer-vbri'] = vbri
    source = (samples/'mpeg1-stereo-vbr.mp3').read_bytes()
    assert source[36:40] == b'Xing'
    def save(name, data):
        path = directory/(name+'.mp3')
        path.write_bytes(data)
        cases[name] = path

    for flags, name, version, declared, frames, bad_crc in [
            (15, 'gain-and-delay', b'LAME3.100', len(source), 40, False),
            (15, 'bad-crc', b'LAME3.100', len(source), 40, True),
            (15, 'short-declaration', b'Lavc61.00', 1024, 40, False),
            (3, 'growing', b'Lavf61.00', len(source)*2, 40, False),
            (5, 'toc-infer-size', b'other\x00abc', 0, 40, False),
            (6, 'only-size', b'other\x00abc', len(source), 0, False),
            (1, 'negative-duration', b'LAME3.100', 0, 1, False),
            (0, 'no-counts', b'LAME3.100', 0, 0, False)]:
        data = bytearray(source)
        fields = bytearray(struct.pack('>I', flags))
        if flags & 1:
            fields += struct.pack('>I', frames)
        if flags & 2:
            fields += struct.pack('>I', declared)
        if flags & 4:
            fields += bytes(i * 255 // 99 for i in range(100))
        if flags & 8:
            fields += struct.pack('>I', 87)
        fields += version + bytes([1, 20]) + struct.pack('>IHH', 0x12345678, 0x220f, 0x4037)
        fields += bytes([1, 128]) + ((376 << 12) | (4095 if name == 'negative-duration' else 631)).to_bytes(3, 'big')
        fields += bytes(10)
        data[40:40+len(fields)] = fields
        end = 40 + len(fields)
        data[end:end+2] = struct.pack('>H', crc16(data[:end]) ^ bad_crc)
        save(name, data)
        if name == 'gain-and-delay':
            for offset in [39, 50, end-1, end+1]:
                save(f'truncated-{offset}', data[:offset])
            save('prefixed', b'ID3\x04\x00\x00\x00\x00\x00\x00' + data)
    for name, version in [('vbri', 1), ('invalid-vbri', 2)]:
        data = bytearray(source)
        data[36:54] = struct.pack('>4sHHHII', b'VBRI', version, 30, 71, len(data), 40)
        save(name, data)
    for name, raw in [('bad-header', bytes(4)), ('mp2', b'\xff\xfd\x90\x00'), ('free-format', b'\xff\xfb\x00\x00')]:
        save(name, raw + source[4:])
    # MPEG-2 mono places Xing at byte 13, so a VBRI marker at byte 36 can
    # override its frame and byte counts after its gapless fields were read.
    mixed = bytearray((samples/'mpeg25-mono.mp3').read_bytes())
    mixed[13:29] = struct.pack('>4sIII', b'Xing', 3, 4, len(mixed))
    mixed[29:38] = b'LAME3.100'
    mixed[36:54] = struct.pack('>4sHHHII', b'VBRI', 1, 10, 90, len(mixed), 34)
    save('overlapping-tags', mixed)
    return cases


def frame_start(data):
    if data[:3] != b'ID3':
        return 0
    return 10 + sum((value & 127) << shift for value, shift in zip(data[6:10], (21, 14, 7, 0)))


def comparable_log(log):
    return re.sub(rb' @ 0x[0-9a-fA-F]+', b' @ pointer', log)


def compare(commands, args, data, label, work):
    results = [subprocess.run([cmd, *args], input=data, capture_output=True) for cmd in commands]
    pairs = [(r.returncode, r.stdout, comparable_log(r.stderr)) for r in results]
    if pairs[0] != pairs[1]:
        for name, (status, out, err) in zip(('stock', 'checked'), pairs):
            (work/(label+'-'+name+'.out')).write_bytes(out)
            (work/(label+'-'+name+'.err')).write_bytes(err)
        raise AssertionError((label, [r.returncode for r in results]))
    return pairs[0]


def grade(args):
    work = args.work
    files = media(work, args.samples, args.fate, args.vbri)
    traces = (work/'stock-trace', work/'checked-trace')
    probes = (args.stock/'ffprobe', args.checked or work/'checked-ffprobe')
    observed = Counter()
    rows = []
    for name, path in files.items():
        data = path.read_bytes()
        base = frame_start(data)
        for seek, buf, chunk, toc, start in [(1, 4096, 4096, 1, 0), (0, 4096, 4096, 1, 0),
                                             (1, 41, 7, 2, 17), (0, 41, 7, 2, 0), (1, 512, 43, 0, 0)]:
            label = f'{name}-io-{seek}-{buf}-{toc}'
            status, out, _ = compare(traces, [path, str(seek), str(buf), str(chunk), str(toc),
                                              str(base), str(start)], None, label, work)
            assert status == 0, label
            summary = [line for line in out.splitlines() if line.startswith((b'status ', b'tag ', b'cursor ', b'stream ', b'encoder ', b'gain '))]
            if name == 'gain-and-delay' and seek and buf == 4096:
                assert b'encoder LAME3.100' in summary and any(line.startswith(b'gain -150000 ') and b' 550000 0' in line for line in summary), summary
                assert out.count(b'index ') == 100
            if name == 'bad-crc':
                assert not any(line.startswith((b'encoder ', b'gain ')) for line in summary)
            rows.append({'case': label, 'exit': status, 'state': [line.decode('ascii', 'backslashreplace') for line in summary],
                         'avio_calls': out.count(b'op '), 'index_entries': out.count(b'index '), 'read_callbacks': out.count(b'read '), 'seek_callbacks': out.count(b'seek ')})
            observed['avio'] += 1
        common = ['-v', 'warning', '-f', 'mp3', '-show_packets', '-show_streams', '-show_data_hash', 'sha256', '-of', 'json']
        for mode, switches, pipe in [('file', [], False), ('pipe', [], True),
                ('seek-toc', ['-usetoc', '1', '-read_intervals', '0.13%+#3'], False),
                ('seek-fast', ['-fflags', '+fastseek', '-read_intervals', '0.23%+#2'], False)]:
            label = f'{name}-{mode}'
            status, out, _ = compare(probes, [*common, *switches, '-i', 'pipe:0' if pipe else path], data if pipe else None, label, work)
            record = json.loads(out)
            rows.append({'case': label, 'exit': status, 'packets': len(record.get('packets', [])), 'streams': len(record.get('streams', []))})
            observed[mode] += 1
    summary = {'fixtures': len(files), 'matched': dict(observed), 'rows': rows}
    (work/'tag-comparison.json').write_text(json.dumps(summary, indent=2) + '\n')
    print(f'{len(files)} fixtures; matched {dict(observed)}')


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for key in ('stock', 'work', 'samples', 'fate'):
        p.add_argument('--'+key, type=Path, required=True)
    p.add_argument('--vbri', type=Path, help='additional Fraunhofer VBRI sample')
    p.add_argument('--checked', type=Path, help='compare public traces using an already-integrated ffprobe')
    p.add_argument('--emitted', type=Path, help='cross-compile the previously exported worker')
    p.add_argument('--native', type=Path, default=ROOT/'core/.lake/build/bin/nativeC')
    p.add_argument('--runtime', type=Path, default=ROOT/'core/runtime')
    args = p.parse_args()
    for key, value in vars(args).items():
        if isinstance(value, Path):
            setattr(args, key, value.resolve())
    args.work.mkdir(parents=True, exist_ok=True)
    build(args)
    grade(args)


if __name__ == '__main__':
    main()
