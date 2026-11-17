"""Compare registered decoder initialization, output routing and native FP dispatch."""
import argparse
from collections import Counter
import os
from pathlib import Path
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0,str(ROOT))
from ports.ffmpeg.mpaudio.adu.check import asc, link, member, packets
from ports.ffmpeg.mpaudio.spectral_registered_check import compile_command


def prepare(build, out, cc, sanitizer):
    out.mkdir(exist_ok=True,parents=True)
    target = 'libavutil/float_dsp.c'
    src = (build/'src').resolve()
    text = (src/target).read_text()
    at = text.index('{',text.index('avpriv_float_dsp_alloc('))+1
    text = ('#include <stdlib.h>\n#include <stdio.h>\n'+text[:at]+'''
    if (getenv("VIVE_MPA_TEST_DENY_DSP")) {
        fputs("refused float DSP allocation\\n", stderr);
        return NULL;
    }
'''+text[at:])
    source, obj = out/'float_dsp.c', out/'float_dsp.o'
    source.write_text(text)
    cmd, original = compile_command(build,target)
    cmd[cmd.index(original)], cmd[cmd.index('-o')+1] = source, obj
    if '-MF' in cmd:
        cmd[cmd.index('-MF')+1] = out/'float_dsp.d'
    subprocess.run([cmd[0],'-I'+str(src/'libavutil'),*cmd[1:]],cwd=build,check=True)
    link(build,out/'api',cc,[obj],sanitizer)
    return out/'api'


def grade(args):
    work = args.work.resolve()
    work.mkdir(parents=True,exist_ok=True)
    san = ['-fsanitize=address,undefined','-fno-sanitize-recover=all'] if args.sanitize else []
    bins = [prepare(b.resolve(),work/n,args.cc,san) for b,n in ((args.stock,'stock'),(args.checked,'checked'))]
    stream = packets(args.samples/'mpeg1-stereo-vbr.mp3')[1:7]
    counts = Counter()
    for codec in ('mp3','mp3float','mp3adu','mp3adufloat','mp3on4','mp3on4float'):
        wired = [member(adu) if 'on4' in codec else adu if 'adu' in codec else raw for raw,adu in stream]
        wire, pcm = work/'wire', work/'pcm'
        wire.write_bytes(b''.join(struct.pack('<I',len(p))+p for p in wired))
        cfg = asc(2).hex() if 'on4' in codec else ''
        def compare(env, packed):
            rows = []
            for exe in bins:
                result = subprocess.run([exe,codec,'1','48000',str(packed),cfg,wire,pcm],
                                        capture_output=True,check=True,env=os.environ|env)
                rows.append((result.stdout,result.stderr,pcm.read_bytes()))
            ref, checked = rows
            assert ref == checked, (codec, env, packed, ref[0], checked[0], ref[1], checked[1],
                                    next((i for i,(a,b) in enumerate(zip(ref[2],checked[2])) if a != b),None))
            return checked
        trace, log, out = compare({'VIVE_MPA_TEST_DENY_DSP':'1'}, 0)
        if 'float' in codec:
            assert b'open -12 ' in trace and b'refused float DSP allocation' in log and not out
        else:
            assert b'open 0 ' in trace and b'refused float DSP allocation' not in log and out
        counts['allocator_sessions'] += 1
        for mode in range(4):
            for scalar in (False,True):
                for packed in (0,1):
                    env = {'VIVE_MPA_TEST_ROUND':str(mode)}
                    if scalar: env['VIVE_MPA_TEST_SCALAR']='1'
                    if packed: env['VIVE_MPA_TEST_BITEXACT']='1'
                    trace, _, pcm_bytes = compare(env, packed)
                    assert trace.count(b'frame ') == len(stream) and any(pcm_bytes)
                    counts['numeric_sessions'] += 1
                    counts['pcm_bytes'] += len(pcm_bytes)
    return dict(counts)


if __name__ == '__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for arg in ('stock','checked','samples','work'):
        p.add_argument('--'+arg,type=Path,required=True)
    p.add_argument('--cc',default=os.environ.get('CC','cc'))
    p.add_argument('--sanitize',action='store_true')
    print(grade(p.parse_args()))
