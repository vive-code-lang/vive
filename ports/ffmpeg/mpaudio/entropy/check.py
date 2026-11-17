"""Compare registered Layer III PCM, hybrid words, bitreaders, and diagnostics against stock."""
import argparse
from collections import Counter
import json
import os
from pathlib import Path
import re
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[3]))
from ports.ffmpeg.mpaudio.adu.check import packets
from ports.ffmpeg.mpaudio.spectral_registered_check import compile_command, make_command


def observed(build, out, overlay=None, link=None, debug=False):
    source = (build / 'src/libavcodec').resolve()
    out.mkdir(parents=True, exist_ok=True)
    path = (overlay/'libavcodec' if overlay else source)/'mpegaudiodec_template.c'
    text = path.read_text()
    before = '/* Following is an optimized code for'
    after = '/* Reorder short blocks from bitstream order'
    assert text.count(before) == text.count(after) == 1
    text = text.replace(before, '#define huffman_decode entropy_unobserved\n'+before)
    text = text.replace(after, '#undef huffman_decode\n#include "'+str(HERE/'observe.h')+'"\n'+after)
    template = out/'observed.c'
    template.write_text(text)
    args = ['-I'+str(source)]
    if debug:
        args.append('-DDEBUG')
    if overlay:
        args += ['-I'+str(overlay), '-I'+str(link/'include'), '-DCONFIG_LIBVIVE_MPAUDIO=1']
    units = []
    for variant in ('fixed', 'float'):
        name = 'mpegaudiodec_'+variant
        entry, obj = out/(name+'.c'), out/(name+'.o')
        entry.write_text((source/entry.name).read_text().replace('"mpegaudiodec_template.c"', f'"{template}"'))
        cmd, original = compile_command(build, 'libavcodec/'+entry.name)
        cmd[cmd.index(original)] = entry
        cmd[cmd.index('-o')+1] = obj
        if '-MF' in cmd:
            cmd[cmd.index('-MF')+1] = out/(name+'.d')
        subprocess.run([cmd[0], *args, *cmd[1:]], cwd=build, check=True)
        units.append(obj)
    if overlay:
        owned = {u.name for u in units}
        units += sorted(p for p in overlay.glob('*.o') if p.name not in owned)
    cmd = make_command(build, 'ffmpeg_g', '-W', 'libavcodec/libavcodec.a')
    exe = out/'ffmpeg'
    cmd[cmd.index('-o')+1] = exe
    where = next(i for i, a in enumerate(cmd) if a in ('-lavformat', 'libavformat/libavformat.a'))
    cmd[where:where] = units
    if link:
        cmd += [link/'libvive_mpaudio.a', '-lm']
    subprocess.run(cmd, cwd=build, check=True)
    return exe


def grade(stock, checked, samples, work, overlay=None, link=None):
    binaries = [observed(stock,work/'stock'), observed(checked,work/'checked',overlay,link)]
    trace = work/'granules.bin'
    cases = [(p,False) for p in sorted(samples.rglob('*')) if p.suffix in ('.mp3','.bit')]
    target = samples/'mpeg1-stereo-vbr.mp3'
    frames = [frame for frame, _ in packets(target)]
    short = work/'short.mp3'
    short.write_bytes(b''.join(frames[:8]) + frames[8][:90])
    damaged = work/'damaged.mp3'
    frame = bytearray(frames[6])
    offset = len(frame) // 2
    frame[offset:offset+106] = bytes(106)
    damaged.write_bytes(b''.join([*frames[:6], frame, *frames[7:12]]))
    cases += [(short, False), (damaged, False), (target, True)]
    counts = Counter()
    flags = re.compile(rb'overread, skip -?\d+ enddists: -?\d+ -?\d+|bits_left=-?\d+')
    for path, probes in cases:
        for codec, fmt in [('mp3','s16le'), ('mp3float','f32le')]:
            args = ['-nostats', '-v', 'info', '-threads', '1', '-c:a',codec,'-f','mp3','-i',path,'-f',fmt,'-']
            outcomes = []
            env = os.environ | {'VIVE_MPA_ENTROPY_TRACE':str(trace)}
            if probes:
                env['VIVE_MPA_ENTROPY_PROBES'] = '1'
            for exe in binaries:
                trace.write_bytes(b'')
                proc = subprocess.run([exe,*args], capture_output=True, env=env)
                outcomes.append((proc.returncode, proc.stdout, trace.read_bytes(), flags.findall(proc.stderr)))
            ref, actual = outcomes
            for key, x, y in zip(('exit','pcm','state','diagnostics'),ref,actual):
                if x != y:
                    if key == 'state':
                        n = next((i for i,(a,b) in enumerate(zip(x,y)) if a!=b), min(len(x),len(y)))
                        raise AssertionError((path.name,codec,key,'record',n//2340,'byte',n%2340))
                    raise AssertionError((path.name,codec,key,str(x)[:80],str(y)[:80]))
            rows = ref[2]
            assert len(rows) % 2340 == 0
            tags = [struct.unpack_from('=i',rows,off)[0] for off in range(0,len(rows),2340)]
            if path in (short, damaged):
                assert tags and ref[1], (path.name, codec)
            counts['direct_granules'] += sum(tag != 0 for tag in tags)
            counts['media_granules'] += tags.count(0)
            if probes:
                assert set(tags) == set(range(1601))
                assert any(d.startswith(b'bits_left=') and int(d[10:]) > 0 for d in ref[3])
                for diag in (b'overread, skip', b'bits_left=-'):
                    assert any(d.startswith(diag) for d in ref[3]), (codec,diag)
            counts['decodes'] += 1
            counts['pcm_bytes'] += len(ref[1])
            counts['diagnostics'] += len(ref[3])
    debug_bins = [observed(stock,work/'stock-debug',debug=True),
                  observed(checked,work/'checked-debug',overlay,link,debug=True)]
    patterns = re.compile(rb'region=\d+ n=\d+ y=\d+ exp=-?\d+|t=\d+ code=\d+')
    for codec, fmt in [('mp3','s16le'), ('mp3float','f32le')]:
        args = ['-nostats','-v','repeat+debug','-threads','1','-c:a',codec,'-f','mp3',
                '-i',short,'-f',fmt,'-']
        outputs = []
        for exe in debug_bins:
            trace.write_bytes(b'')
            run = subprocess.run([exe,*args],capture_output=True,
                                 env=os.environ | {'VIVE_MPA_ENTROPY_TRACE':str(trace)})
            outputs.append((run.returncode, run.stdout, patterns.findall(run.stderr)))
        assert outputs[0] == outputs[1] and outputs[0][0] == 0 and outputs[0][1], codec
        symbols = outputs[0][2]
        assert any(x.startswith(b'region=') for x in symbols) and any(x.startswith(b't=') for x in symbols)
        counts['debug_symbols'] += len(symbols)
    counts['fixed_numeric_refusals'] = 1
    return counts


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    for name in ('stock','checked','samples','work','overlay','link'):
        p.add_argument('--'+name, type=Path, required=name not in ('overlay','link'))
    args=p.parse_args()
    print(json.dumps(grade(**{k:v.resolve() if v else None for k,v in vars(args).items()}),indent=2))
