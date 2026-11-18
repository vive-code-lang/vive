"""Compare a registered MPEG audio encoder with its installed vendor library."""
import argparse
from importlib import import_module
import json
import os
from pathlib import Path
import re
import shutil
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from ports.ffmpeg.mpaudio.spectral_registered_check import compile_command
from ports.ffmpeg.upstream.native_probe import relink


def build(stock, out, name, native, runtime, emitted):
    package = HERE/name
    owner = import_module('ports.ffmpeg.mpaudio.external.'+name+'.build')
    cc = next(row[3:] for row in (stock/'ffbuild/config.mak').read_text().splitlines() if row.startswith('CC='))
    objects = owner.objects(out, native, cc, runtime, emitted=emitted)
    path = 'libavcodec/'+owner.CODEC+'.c'
    original = stock/'src'/path
    overlay = out/path
    overlay.parent.mkdir(exist_ok=True)
    shutil.copyfile(original, overlay)
    subprocess.run(['git', 'apply', package/'registration.patch'], cwd=out, check=True,
                   env=os.environ | {'GIT_CEILING_DIRECTORIES': str(out.parent)})
    for checked, mode in [(False, 'stock'), (True, 'checked')]:
        flags = ['-I', original.parent, '-I', HERE]
        if checked: flags += ['-DCONFIG_LIBVIVE_MPAUDIO=1', '-I', out/'include']
        for client in ([True] if not checked else [False, True]):
            stem = mode + ('-client' if client else '-ffmpeg')
            src, obj = out/(stem+'.c'), out/(stem+'.o')
            text = (overlay if checked else original).read_text()
            src.write_text(text + ('\n#include "client.c"\n' if client else ''))
            command, input_ = compile_command(stock, path)
            command[command.index(input_)] = src
            command[command.index('-o')+1] = obj
            if '-MF' in command: command[command.index('-MF')+1] = obj.with_suffix('.d')
            subprocess.run([command[0], *flags, *command[1:]], check=True, cwd=stock)
            relink(stock, obj, out/stem, objects if checked else (), probe=client)
            if checked and not client:
                symbols = subprocess.check_output(['nm','-u',obj], text=True)
                assert all('vive_'+root in symbols for root in owner.CALLERS), symbols
    return owner


def compare(commands, args, out, label, data=None):
    run = [subprocess.run([exe, *args], input=data, capture_output=True) for exe in commands]
    records = [(r.returncode, r.stdout, re.sub(rb' @ 0x[0-9a-fA-F]+', b' @ address', r.stderr)) for r in run]
    if records[0] != records[1]:
        for arm, result in zip(('stock','checked'),records):
            (out/(label+'-'+arm+'.stdout')).write_bytes(result[1])
            (out/(label+'-'+arm+'.stderr')).write_bytes(result[2])
        raise AssertionError((label, [r.returncode for r in run]))
    return records[0]


def events(data):
    at = 0
    while at < len(data):
        event = struct.unpack_from('=8q', data, at)
        at += 64 + (event[1] if event[0] in (5,6) else 0)
        yield event


def grade(stock, out, owner, cases):
    codec = owner.CODEC
    rows=[]
    for i, case in enumerate(cases.CASES):
        rc, trace, _ = compare((out/'stock-client',out/'checked-client'), [codec,*map(str,case)], out, 'api-'+str(i))
        assert rc == 0, (i,rc)
        log = list(events(trace)); packets=[e for e in log if e[0]==5]
        rows.append({'args':case,'open':log[0][1:],'packets':len(packets),'bytes':sum(e[1] for e in packets),
                     'side_data':sum(e[6] for e in packets), 'failed_sends':[e[2] for e in log if e[0]==3 and e[2]<0]})
    assert any(r['packets'] for r in rows)
    media=[]
    for rate,channels,fmt,opts,expected in cases.CLI:
        samples=[((i*31337 + (i*i>>5)) & 65535)-32768 for i in range((1152*7+17)*channels)]
        data=struct.pack('<%dh'%len(samples), *samples)
        suffix = owner.MUXER
        args=['-v','error','-f','s16le','-ar',str(rate),'-ac',str(channels),'-i','pipe:0','-c:a',codec,'-sample_fmt',fmt,*opts,'-f',suffix]
        if suffix=='mp3': args += ['-write_xing','0','-id3v2_version','0']
        rc, audio, _=compare((stock/'ffmpeg',out/'checked-ffmpeg'),[*args,'pipe:1'],out,'cli-'+str(len(media)),data)
        assert rc==expected and (audio or rc), (codec,args,rc)
        media.append({'rate':rate,'channels':channels,'sample_fmt':fmt,'options':opts,'exit':rc,'bytes':len(audio)})
    report={'encoder':codec,'api':rows,'cli':media}
    (out/'comparison.json').write_text(json.dumps(report,indent=2)+'\n')
    print(codec,len(rows),'API cases,',sum(r['packets'] for r in rows),'packets,',sum(r['bytes'] for r in rows),'packet bytes,',len(media),'CLI encodes')


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('name');p.add_argument('--stock',type=Path,required=True);p.add_argument('--out',type=Path,required=True)
    p.add_argument('--native',type=Path,default=ROOT/'core/.lake/build/bin/nativeC');p.add_argument('--runtime',type=Path,default=ROOT/'core/runtime')
    p.add_argument('--emitted',type=Path);a=p.parse_args();out=a.out.resolve();out.mkdir(parents=True,exist_ok=True)
    stock=a.stock.resolve();owner=build(stock,out,a.name,a.native.resolve(),a.runtime.resolve(),a.emitted and a.emitted.resolve());grade(stock,out,owner,import_module('ports.ffmpeg.mpaudio.external.'+a.name+'.cases'))


if __name__=='__main__': main()
