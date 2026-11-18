"""Compare registered MP3 stream-copy and public AVFormat results with stock FFmpeg."""
import argparse
from collections import Counter
from pathlib import Path
import os
import re
import struct
import subprocess
import sys
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[3]
sys.path.insert(0,str(ROOT))
from ports.ffmpeg.mpaudio.adu.check import packets
from ports.ffmpeg.mpaudio.spectral_registered_check import compile_command,make_command
from ports.ffmpeg.mpaudio.mux.build import objects


def qualify(args):
    b,w=args.stock.resolve(),args.work.resolve()
    w.mkdir(exist_ok=True,parents=True)
    src=(b/'src').resolve()
    units=objects(w,args.native,args.cc,args.runtime,emitted=args.emitted)
    unit='libavformat/mp3enc.c'
    c=w/unit
    c.parent.mkdir(exist_ok=True)
    from shutil import copyfile
    copyfile(src/unit,c)
    subprocess.run(['git','apply','--include='+unit,args.patch.resolve()],cwd=w,check=True)
    def compile_mux(source, name, checked):
        cmd,orig=compile_command(b,unit)
        obj=w/(name+'.o')
        cmd[cmd.index(orig)]=source
        cmd[cmd.index('-o')+1]=obj
        if '-MF' in cmd:cmd[cmd.index('-MF')+1]=w/(name+'.d')
        cmd[1:1]=['-I'+str(w/'include'),'-I'+str(src/'libavformat')]
        if checked:cmd.insert(1,'-DCONFIG_LIBVIVE_MPAUDIO=1')
        subprocess.run(cmd,cwd=b,check=True)
        return obj
    obj=compile_mux(c,'mp3enc',True)
    fault_objects=[]
    for original,name,checked in ((src/unit,'stock-fault',False),(c,'checked-fault',True)):
        source=w/(name+'.c')
        text=original.read_text()
        marker='static int id3v1_set_string('
        if checked: marker='#if !CONFIG_LIBVIVE_MPAUDIO'
        source.write_text(text.replace(marker,'#include "'+str(HERE/'failures.h')+'"\n'+marker,1))
        fault_objects.append(compile_mux(source,name,checked))
    link=make_command(b,'ffmpeg_g','-W','libavformat/libavformat.a')
    at=next(i for i,x in enumerate(link) if x in ('-lavformat','libavformat/libavformat.a'))
    checked=w/'ffmpeg'
    cli=link.copy(); cli[cli.index('-o')+1]=checked;cli[at:at]=[obj,*units]
    subprocess.run(cli,cwd=b,check=True)
    probes=[]
    for name,extra in (('stock-api',[fault_objects[0]]),('checked-api',[fault_objects[1],*units])):
        ext=[x for x in link if x.startswith('-L')]
        exe=w/name
        subprocess.run([link[0],'-I',b,'-I',src,*ext,HERE/'probe.c',*extra,*link[at:],'-o',exe],cwd=b,check=True)
        probes.append(exe)
    totals=Counter()
    for path in sorted(args.samples.glob('mpeg*.mp3')):
        for version in (0,3,4):
            for id3,xing,pipe in ((0,0,False),(1,1,False),(1,1,True)):
                rows=[]
                for exe in (b/'ffmpeg',checked):
                    out='pipe:1' if pipe else w/'output.mp3'
                    opts=['-v','error','-y','-i',path,'-map','0:a:0','-c','copy','-map_metadata','-1',
                          '-fflags','+bitexact','-metadata','title=plain title','-metadata','artist=Über',
                          '-metadata','album='+'long album'*8,'-metadata','date=2001','-metadata','track=8/12',
                          '-metadata','genre=jAZZ','-metadata','comment=Hi','-metadata:s:a','encoder=Lavc libmp3lame',
                          '-id3v2_version',str(version),'-write_id3v1',str(id3),'-write_xing',str(xing),'-f','mp3',out]
                    run=subprocess.run([exe,*opts],check=True,capture_output=True)
                    rows.append(run.stdout if pipe else out.read_bytes())
                assert rows[0] and rows[0]==rows[1], (path,version,id3,xing,pipe)
                totals['cli_files']+=1;totals['cli_bytes']+=len(rows[0])
    wire=w/'frames'
    wire.write_bytes(b''.join(struct.pack('<I',len(raw))+raw for raw,_ in packets(args.samples/'mpeg1-stereo-vbr.mp3')[1:]))
    cases=[('many',0,3,1660,1),('damaged',0,4,24,1),('late',2,4,8,1),('duplicate',1,3,8,1),
           ('missing',2,4,8,1),('picture-first',1,4,8,1),('pipe',1,3,8,0),('disabled',1,0,0,1),
           ('no-audio',1,4,0,1),('wrong-codec',0,4,0,1),('two-audio',0,4,0,1),
           ('data-stream',0,4,0,1),('unsupported-rate',0,4,2,1),('unsupported-layout',0,3,2,1)]
    workloads=[(case,None) for case in cases]
    workloads += [(('late',2,4,8,1),fault) for fault in ('queue','write','metadata','apic')]
    for case,fault in workloads:
        rows=[]
        env=os.environ | ({'VIVE_MPA_MUX_FAULT':fault} if fault else {})
        for exe in probes:
            out=w/'api-output.mp3'
            run=subprocess.run([exe,*map(str,case),wire,out],env=env,capture_output=True,check=True)
            messages=re.sub(rb' @ 0x[0-9a-f]+',b'',run.stderr)
            rows.append((run.stdout,messages,out.read_bytes()))
        if rows[0]!=rows[1]:
            cut=next((i for i,(a,b) in enumerate(zip(rows[0][2],rows[1][2])) if a!=b),None)
            raise AssertionError((case,rows[0][:2],rows[1][:2],len(rows[0][2]),len(rows[1][2]),cut))
        if not fault and case[0] in ('late','duplicate','picture-first','pipe'):
            assert b'APIC' in rows[0][2] and b'Cover' in rows[0][2]
        if fault: totals['fault_sessions']+=1
        totals['api_sessions']+=1;totals['api_bytes']+=len(rows[0][2])
    return dict(totals)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for name in ('stock','work','samples','patch'):p.add_argument('--'+name,type=Path,required=True)
    p.add_argument('--cc',default='clang')
    p.add_argument('--native',type=Path,default=ROOT/'core/.lake/build/bin/nativeC')
    p.add_argument('--runtime',type=Path,default=ROOT/'core/runtime')
    p.add_argument('--emitted',type=Path)
    print(qualify(p.parse_args()))
