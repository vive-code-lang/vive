"""Compare the registered RFC 5219 handler with FFmpeg through RTP and public SDP."""
import argparse
from collections import Counter
import filecmp
import json
from pathlib import Path
import shutil
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from ports.ffmpeg.mpaudio.adu.check import packets
from ports.ffmpeg.mpaudio.rtp.build import library
from ports.ffmpeg.mpaudio.spectral_registered_check import compile_command, make_command

SOURCE = 'libavformat/rtpdec_mpa_robust.c'


def programs(args):
    build, work = args.stock.resolve(), args.work.resolve()
    archive = library(work, args.native, args.cc, args.runtime, emitted=args.emitted)
    comp, original = compile_command(build, SOURCE)
    link = make_command(build, 'ffprobe_g', '-W', 'libavformat/libavformat.a')
    src = (build/'src').resolve()
    for selected in (False, True):
        target = work/('checked' if selected else 'stock')
        local = target/'libavformat'
        local.mkdir(parents=True, exist_ok=True)
        source = local/Path(SOURCE).name
        shutil.copyfile(src/SOURCE, source)
        if selected:
            subprocess.run(['patch','-s','-p1','-i', HERE/'registration.patch'], cwd=target, check=True)
        instrumented = source.read_text().replace('struct PayloadContext {',
                                                  '#include "observe.h"\nstruct PayloadContext {')
        (target/'rtp_mpa_under_test.c').write_text(instrumented)
        config = (build/'config.h').read_text()
        (target/'config.h').write_text(config+'\n#define CONFIG_LIBVIVE_MPAUDIO '+str(int(selected))+'\n')

        def compile_unit(name, source, *flags):
            unit = target/(name+'.o')
            command = list(comp)
            command[command.index(original)] = source
            command[command.index('-o')+1] = unit
            if '-MF' in command: command[command.index('-MF')+1] = target/(name+'.d')
            command[1:1] = ['-I', target, '-I', work/'include', '-I', src/'libavformat', '-I', HERE, *flags]
            subprocess.run(command, cwd=build, check=True)
            return unit

        production = compile_unit('provider', source)
        imports = {line.split()[-1].lstrip('_') for line in
                   subprocess.check_output(['nm','-u',production], text=True).splitlines() if line.split()}
        roots = {n for n in imports if n.startswith('vive_mpa_rtp_')}
        assert roots == ({'vive_mpa_rtp_parse','vive_mpa_rtp_close'} if selected else set()), roots
        for name, units in [('direct', [compile_unit('observed', HERE/'probe.c')]),
                            ('public', [compile_unit('public', HERE/'probe.c', '-DMPA_RTP_PUBLIC_ONLY'), production])]:
            command = [x for x in link if not x.endswith('.o')]
            command[command.index('-o')+1] = target/name
            i = command.index('-o')
            command[i:i] = [*units, *([archive] if selected else [])]
            subprocess.run(command, cwd=build, check=True)
        yield target


def fixture(path, work, raw):
    # The default MPEG audio parser looks for the sync word. The ADU decoder
    # itself also accepts interleaving bits in those positions.
    frames = [adu if raw else physical[:4]+adu[4:] for physical, adu in packets(path)]
    encoded = []
    clock = 0xfffff000
    def emit(payload):
        seq = (65525 + len(encoded)) & 65535
        encoded.append(struct.pack('>BBHII', 0x80, 0xe0, seq, clock & 0xffffffff, 0xcafebeef) + payload)
    def header(size, cont=False):
        return (0x4000 | (int(cont) << 15) | size).to_bytes(2, 'big')
    emit(b'\x81\x00')
    emit(b'\x81\x00')
    emit(b'\x40')
    emit(header(9) + b'X')
    emit(header(10, True) + b'YZ')
    at = 0
    while at < len(frames):
        f = frames[at]
        h = header(len(f))
        if at % 5 == 0 and at+1 < len(frames):
            following = frames[at+1]
            emit(h + f + header(len(following)) + following)
            at += 2
        else:
            if at % 5 in (2, 3):
                # Replace an unfinished fragment, then finish the real ADU in three parts.
                emit(header(len(f)+7) + b'X')
                a, b = len(f)//3, 2*len(f)//3
                emit(h + f[:a])
                emit(header(len(f), True) + f[a:b])
                emit(header(len(f), True) + f[b:])
            else:
                emit(h + f)
            at += 1
        clock += 2351
    def store(suffix, rows):
        p = work/(path.stem+'-'+str(raw)+suffix)
        p.write_bytes(b''.join(len(row).to_bytes(2,'big') + row for row in rows))
        return p
    return store('.rtp', encoded), store('.adu', frames), len(encoded)


def run(args):
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    stock, checked = programs(args)
    def compare(name, params):
        summaries = []
        for target in (stock, checked):
            exe = target/('public' if params else 'direct')
            with (target/(name+'.bin')).open('wb') as out:
                result = subprocess.run([exe, *params], stdout=out, stderr=subprocess.PIPE)
            if result.returncode:
                raise RuntimeError((exe, name, result.returncode, result.stderr.decode(errors='replace')))
            summaries.append(result.stderr.decode().strip())
        if summaries[0] != summaries[1] or not filecmp.cmp(stock/(name+'.bin'),
                                                            checked/(name+'.bin'), shallow=False):
            raise ValueError((name, summaries))
        return dict(item.split('=',1) for item in summaries[0].split())
    direct = compare('direct', [])
    print('direct',direct,flush=True)
    aggregate = Counter()
    for p in sorted(args.samples.glob('mpeg*.mp3')):
        for raw in (0, 1):
            stream, expected, datagrams = fixture(p, work, raw)
            for decoder in ('mp3adu', 'mp3adufloat'):
                row = compare(p.stem+'-'+decoder+'-'+str(raw), [stream, expected, decoder, str(raw)])
                aggregate.update({key:int(row[key]) for key in ('calls','errors','warnings','adu_bytes','frames','pcm_bytes')})
                aggregate['rtp_datagrams'] += datagrams
                aggregate['sessions'] += 1
    assert aggregate['sessions'] and aggregate['frames']
    result = dict(direct=direct, public_sdp=dict(aggregate))
    (work/'result.json').write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(result,sort_keys=True))


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--stock', type=Path, required=True)
    p.add_argument('--work', type=Path, required=True)
    p.add_argument('--samples', type=Path, required=True)
    p.add_argument('--native', type=Path, default=ROOT/'core/.lake/build/bin/nativeC')
    p.add_argument('--runtime', type=Path, default=ROOT/'core/runtime')
    p.add_argument('--emitted', type=Path)
    p.add_argument('--cc', default='cc')
    run(p.parse_args())
