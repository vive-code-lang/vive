"""Compare the ordered DEBUG callbacks made while real Shine and LAME wrappers parse output."""
import argparse
from collections import Counter
from importlib import import_module
import json
import os
from pathlib import Path
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from ports.ffmpeg.mpaudio.external.check import build, grade
from ports.ffmpeg.mpaudio.spectral_registered_check import compile_command
from ports.ffmpeg.upstream.native_probe import recipe


def compile_source(stock, relative, source, obj, flags):
    command, original = compile_command(stock, relative)
    command[command.index(original)] = source
    command[command.index('-o')+1] = obj
    if '-MF' in command:
        command[command.index('-MF')+1] = obj.with_suffix('.d')
    subprocess.run([command[0], *flags, *command[1:]], cwd=stock, check=True)


def programs(stock, work, owner, name, debug):
    flags = ['-I', stock/'src/libavcodec', '-I', HERE, '-I', work/'include']
    if debug:
        flags.append('-DDEBUG=1')
    mode = 'debug' if debug else 'ordinary'
    folder = work/mode
    folder.mkdir(exist_ok=True)
    decoded = 'libavcodec/mpegaudiodecheader.c'
    header = folder/'mpegaudiodecheader.o'
    compile_source(stock,decoded,stock/'src'/decoded,header,flags)
    relative = 'libavcodec/'+owner.CODEC+'.c'
    executables = []
    for checked, arm in [(False,'stock'),(True,'checked')]:
        src, obj, exe = (folder/(arm+suffix) for suffix in ('.c','.o',''))
        upstream = (work/relative) if checked else (stock/'src'/relative)
        src.write_text(upstream.read_text()+'\n#include "debug_client.h"\n')
        compile_source(stock,relative,src,obj,[*flags, f'-DCONFIG_LIBVIVE_MPAUDIO={int(checked)}',
                                               f'-DTRACE_SHINE={int(name == "shine")}'])
        link = recipe(stock,'libavcodec/libavcodec.a','ffmpeg_g')
        link = [arg for arg in link if not (arg.startswith('fftools/') and arg.endswith('.o'))]
        link[link.index('-o')+1] = exe
        objects = [work/(root+'.o') for root in owner.ROOTS] if checked else []
        subprocess.run([link[0],obj,header,*objects,*link[1:]],cwd=stock,check=True)
        executables.append(exe)
    return executables


def callbacks(trace):
    at = 0
    while at < len(trace):
        context, fmt_len, size = struct.unpack_from('=III',trace,at)
        at += 12
        fmt = trace[at:at+fmt_len]
        at += fmt_len
        message = trace[at:at+size]
        at += size
        yield context,fmt,message


def compare(executables, cases, codec):
    summary, fragments = [], Counter()
    for i, args in enumerate([['headers'], *[[codec,*map(str,c)] for c in cases.CASES]]):
        runs=[]
        for exe in executables:
            path = exe.with_name(exe.name+f'-{i}.trace')
            result = subprocess.run([exe,*args],env=os.environ|{'MPA_DEBUG_TRACE':str(path)},capture_output=True)
            result.check_returncode()
            runs.append((path.read_bytes(),result.stdout))
        assert runs[0] == runs[1], (codec,executables[0].parent,i)
        seq = list(callbacks(runs[0][0]))
        headers = [fmt for context,fmt,_ in seq if not context and
                   (fmt.startswith(b'layer%d') or fmt in (b'ms-',b'i-',b'mono',b'stereo',b'\n'))]
        fragments.update(x.decode() for x in headers)
        summary.append({'case':i,'debug_calls':len(seq),'header_calls':len(headers)})
    return {'cases':summary,'fragments':dict(fragments),'debug_calls':sum(r['debug_calls'] for r in summary),
            'header_calls':sum(fragments.values())}


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--stock',type=Path,required=True)
    p.add_argument('--out',type=Path,required=True)
    p.add_argument('--native',type=Path,default=ROOT/'core/.lake/build/bin/nativeC')
    p.add_argument('--runtime',type=Path,default=ROOT/'core/runtime')
    p.add_argument('--emitted',type=Path)
    a=p.parse_args();stock=a.stock.resolve();out=a.out.resolve();reports={}
    for name in ('shine','lame'):
        work=out/name;work.mkdir(parents=True,exist_ok=True)
        owner=build(stock,work,name,a.native.resolve(),a.runtime.resolve(),a.emitted and a.emitted.resolve()/name)
        cases=import_module('ports.ffmpeg.mpaudio.external.'+name+'.cases')
        grade(stock,work,owner,cases)
        reports[name]={}
        for mode,debug in [('ordinary',False),('debug',True)]:
            exes=programs(stock,work,owner,name,debug)
            report=compare(exes,cases,owner.CODEC)
            if debug:
                assert all(report['fragments'].get(f) for f in ('ms-','i-','mono','stereo','\n')), report
            else:
                assert report['header_calls']==0,report
            reports[name][mode]=report
            print(name,mode,len(report['cases']),'cases',report['header_calls'],'header callbacks',flush=True)
    (out/'debug-summary.json').write_text(json.dumps(reports,indent=2)+'\n')


if __name__=='__main__': main()
