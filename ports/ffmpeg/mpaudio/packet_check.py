"""Verify physical MPEG packet boundaries on files and nonseekable inputs."""
import argparse
import json
import os
from pathlib import Path
import selectors
import subprocess as sp
import tempfile
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from frame_check import HERE, ROOT, header


def compile_copy(native, out, cc, sanitize):
    cflags = ['-O1','-g','-fsanitize=address,undefined','-fno-omit-frame-pointer'] if sanitize else ['-O2']
    programs=[]
    for proc in ('mpa_prefix','mpa_footer'):
        name=out/(proc+'.c');programs.append(name)
        with name.open('wb') as f: sp.run([native,'export',HERE/'packet.vive',proc,'vive_'+proc],stdout=f,check=True)
    binary=out/'packet_copy'
    sp.run([cc,*cflags,'-I',ROOT/'core/runtime',HERE/'packet_copy.c',HERE/'stream.c',*programs,'-o',binary],check=True)
    return binary


def run(binary, data, path, pipe, allow_short=False):
    path.write_bytes(data)
    options=['--allow-short-audio'] if allow_short else []
    # File-backed output avoids bidirectional pipe backpressure while the input
    # is deliberately a real, non-seekable pipe. The held-writer test below
    # separately observes the exact instant the first output becomes readable.
    with tempfile.TemporaryFile() as output, tempfile.TemporaryFile() as trace:
        p=sp.run([binary,*options,'-' if pipe else path],input=data if pipe else None,stdout=output,stderr=trace,timeout=15)
        output.seek(0); trace.seek(0); log=trace.read()
        assert p.returncode in (0,1), log
        return p.returncode,output.read(),[tuple(map(int,line.split())) for line in log.splitlines()]


def tag(major, body, footer=False):
    size=len(body); syn=bytes((size >> k) & 127 for k in (21,14,7,0))
    rest=bytes([major,0,0x10 if footer else 0])+syn
    return b'ID3'+rest+body+(b'3DI'+rest if footer else b'')


def generated(binary, out):
    # A false sync in a packet payload cannot influence its physical extent.
    h=header(); frame=(h+(header(ver=2)*104))[:417]; assert len(frame)==417
    largest=header(0,2,2,14,0,0,1)+b'\x55'*2877
    lead=tag(2, b'metadata')+tag(3,b'\x17'*9281)+tag(4,b'track',True)
    trailer=b'TAG'+bytes(125); rows=[(len(lead),len(frame)),(len(lead)+len(frame),len(largest))]
    path=out/'packet-test.bin'
    files=[(True,lead+frame+largest+trailer,frame+largest,rows),(True,b'',b'',[]),
           (True,lead+trailer,b'',[]),(False,lead+frame+largest[:-1],frame,rows[:1]),
           (False,frame+b'\xff',frame,[(0,len(frame))]),(False,frame+trailer+b'junk',frame,[(0,len(frame))]),
           (False,header(bitrate=0),b'',[]),(False,b'unsigned'+frame,b'',[]),
           (False,b'ID3\x04\x00\x10\x00\x00\x00\x00'+b'3DI\x03'+bytes(6),b'',[]),
           (False,b'ID3\x04\x00\x00\x80\x00\x00\x01',b'',[]),
           (False,b'ID3\x03\x00\x10'+bytes(4),b'',[]), (False,lead[:-1],b'',[]),
           (False,frame+trailer[:-1],frame,[(0,len(frame))])]
    for ok, data, want, positions in files:
        for pipe in (False,True):
            rc,got,pos=run(binary,data,path,pipe)
            assert (rc,got,pos)==(0 if ok else 1,want,positions),(pipe,len(data),rc,pos)
    p=sp.Popen([binary,'-'],stdin=sp.PIPE,stdout=sp.PIPE,stderr=sp.PIPE,bufsize=0)
    try:
        with selectors.DefaultSelector() as sel:
            sel.register(p.stdout,selectors.EVENT_READ)
            p.stdin.write(lead+frame[:37]); assert not sel.select(.12)
            p.stdin.write(frame[37:]); assert sel.select(5)
            assert os.read(p.stdout.fileno(),len(frame))==frame and p.poll() is None
            p.stdin.write(largest[:19]); assert not sel.select(.12)
            p.stdin.close(); assert p.wait(5)==1 and p.stdout.read()==b''
    finally:
        if p.poll() is None: p.kill();p.wait()
    return {'file_and_pipe_cases':len(files)*2,'held_open_first_frame_bytes':len(frame),'largest_frame_bytes':len(largest)}


def real(binary, probe, samples, out):
    result=[]
    for path in sorted([*samples.glob('*.mp3'), *samples.glob('mp3-conformance/*.bit'),*samples.glob('mpegaudio/*.mp3')]):
        data=path.read_bytes(); c1=run(binary,data,out/'corpus-file.mp3',False); c2=run(binary,data,out/'corpus-file.mp3',True)
        assert c1==c2,(path,c1[0],c2[0]); rc,packets,rows=c1
        partial=0
        if path.name=='compl.bit':
            assert rc==1 and sum(rows[-1])+23==len(data)
            compat1=run(binary,data,out/'corpus-file.mp3',False,True)
            compat2=run(binary,data,out/'corpus-file.mp3',True,True)
            assert compat1==compat2 and compat1[0]==0 and compat1[2][:-1]==rows and compat1[2][-1]==(sum(rows[-1]),23)
            rc,packets,rows=compat1; partial=23
        assert rc==0 and packets == b''.join(data[p:p+n] for p,n in rows), (path,rc,rows[-2:])
        oracle=sp.run([probe,'-hide_banner','-loglevel','error','-f','mp3','-i',path,'-show_packets',
                       '-show_entries','packet=pos,size','-of','json'],capture_output=True,check=True)
        logical=[(int(p['pos']),int(p['size'])) for p in json.loads(oracle.stdout)['packets']]
        delta=len(rows)-len(logical)
        assert delta in (0,1) and rows[delta:]==logical, (path,rows[:2],logical[:2],rows[-1:],logical[-1:])
        if delta:
            p,n=rows[0]; assert b'Xing' in data[p:p+n] or b'Info' in data[p:p+n] or b'VBRI' in data[p:p+n]
        result.append({'input':path.name,'physical':len(rows),'logical':len(logical),'bytes':len(packets),'terminal_short_bytes':partial})
    assert result
    return result


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--native',type=Path,required=True)
    p.add_argument('--out',type=Path,required=True);p.add_argument('--cc',default='cc');p.add_argument('--sanitize',action='store_true')
    p.add_argument('--samples',type=Path);p.add_argument('--ffprobe',type=Path);args=p.parse_args()
    if bool(args.samples)!=bool(args.ffprobe): p.error('--samples and --ffprobe are used together')
    out=args.out.resolve();out.mkdir(parents=True,exist_ok=True);binary=compile_copy(args.native.resolve(),out,args.cc,args.sanitize)
    report={'sanitized':args.sanitize,'generated':generated(binary,out)}
    if args.samples:report['real_files']=real(binary,args.ffprobe.resolve(),args.samples.resolve(),out)
    (out/'packet-check.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))

if __name__=='__main__': main()
