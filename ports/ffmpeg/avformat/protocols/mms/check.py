"""Exercise MMSH/ASF negotiation and media against a local Windows Media-style server."""
import argparse
from contextlib import contextmanager
from http.server import BaseHTTPRequestHandler,ThreadingHTTPServer
import os
from pathlib import Path
import re
import struct
import sys
import tempfile
from threading import Thread
from uuid import UUID

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[2]))
from avformat.protocols.mms.build import ASF, HTTP, TCP
from avformat.protocols.mms import tcp_check
from avformat.protocols.check import observer, verify_callbacks, capture

HDR,DATA,END,CHANGE=0x4824,0x4424,0x4524,0x4324
GUID=[UUID(txt).bytes_le for txt in ('75B22630-668E-11CF-A6D9-00AA0062CE6C',
      '8CABDCA1-A947-11CF-8EE4-00C00C205365','B7DC0791-A9B7-11CF-8EE6-00C00C205365',
      '14E6A5CB-C672-4332-8399-A96952065B5A','5FBF03B5-A92E-11CF-8EE3-00C00C205365')]


def chunk(tag, body=b'', seq=0):
    extra=struct.pack('<I',seq)
    if tag in (HDR,DATA):extra+=struct.pack('<HH',0,len(body)+8)
    return struct.pack('<HH',tag,len(body)+len(extra))+extra+body


def asf(streams=(1,),size=32):
    def obj(guid,n,field,data):
        out=bytearray(n)
        out[:16]=guid;struct.pack_into('<Q',out,16,n)
        out[field:field+len(data)]=data
        return out
    data=bytearray(GUID[0]+bytes(14))
    data+=obj(GUID[1],104,96,struct.pack('<I',size))
    for stream in streams:data+=obj(GUID[2],78,72,struct.pack('<H',stream))
    struct.pack_into('<Q',data,16,len(data))
    return bytes(data)


@contextmanager
def service(responses):
    seen=[]
    class Request(BaseHTTPRequestHandler):
        def log_message(self,*args):pass
        def do_GET(self):
            seen.append((self.path,self.headers.get('User-Agent'),self.headers.get_all('Pragma')))
            i=len(seen)-1
            if i>=len(responses) or responses[i] is None:
                self.send_error(404);return
            body=responses[i]
            self.send_response(200);self.send_header('Content-Type','application/x-mms-framed')
            self.send_header('Content-Length',str(len(body)));self.end_headers()
            try:self.wfile.write(body)
            except OSError:pass
    with ThreadingHTTPServer(('127.0.0.1',0),Request) as http:
        thread=Thread(target=http.serve_forever,kwargs={'poll_interval':.005});thread.start()
        try:yield f'mmsh://127.0.0.1:{http.server_port}/sample',seen
        finally:http.shutdown();thread.join()


def history(exe,responses,ops):
    with service(responses) as (uri,queries):
        trace=capture([exe,uri,*ops],env=dict(os.environ,http_proxy='',no_proxy=''),timeout=10)
        assert trace[0]==0,trace
    return trace,queries


def recordings(reference,work):
    out=work/'fixture.asf'
    pcm=b''.join(struct.pack('<h',((i*31+7)%4096)-2048) for i in range(2048))
    result=capture([reference,'-v','error','-y','-f','s16le','-ar','8000','-ac','1','-i','pipe:0','-c','copy','-f','asf',out],input=pcm,timeout=10)
    assert result[0]==0,result[2]
    media=out.read_bytes();header_end=struct.unpack_from('<Q',media,16)[0]+50
    props=media.index(GUID[1]);packet=struct.unpack_from('<I',media,props+96)[0]
    n=struct.unpack_from('<Q',media,props+56)[0]
    packets=[media[header_end+i*packet:header_end+(i+1)*packet] for i in range(n)]
    assert packets and all(len(p)==packet for p in packets)
    return out,media[:header_end],packets


def inspect(cli,probe,head,packets,local):
    envelope=chunk(HDR,head)
    body=envelope+b''.join(chunk(DATA,p,i) for i,p in enumerate(packets))+chunk(END)
    with service([envelope,body]) as (uri,_):
        ret,out,err=capture([cli,'-v','error','-f','data','-i',uri,'-map','0','-c','copy','-f','data','pipe:1'],
                            env=dict(os.environ,http_proxy='',no_proxy=''),timeout=10)
        assert out==head+b''.join(packets),(ret,len(out),err)
    flags=['-v','quiet','-f','asf','-show_entries','packet=pts,size,stream_index','-of','csv=p=0']
    ordinary=capture([probe,*flags,local])
    with service([envelope,body]) as (uri,_):
        remote=capture([probe,*flags,uri],env=dict(os.environ,http_proxy='',no_proxy=''),timeout=10)
    assert remote==ordinary and ordinary[0]==0 and ordinary[1],(remote,ordinary)
    return ret,out,ordinary


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('build',type=Path)
    p.add_argument('--cc',default=os.environ.get('CC','clang'));args=p.parse_args();root=args.build.resolve()
    verify_callbacks(root,{'mms':ASF,'mmsh':HTTP,'mmst':TCP + ('url_mms_copy',)})
    with tempfile.TemporaryDirectory() as tmp:
        d=Path(tmp);local,real,packets=recordings(root/'stock/ffmpeg',d)
        tiny=asf((1,13,127));init=chunk(HDR,tiny);live=chunk(DATA,b'P\x00A\xff',7)
        good=[init,init+live+chunk(END,seq=8)]
        rows=[(good,['r1000','c0','r3','c0','r64','r1','s0']),
              ([init,init+live+chunk(CHANGE)+chunk(HDR,tiny)+chunk(DATA,b'changed',10)+chunk(END)],['r1000','r64','r64','r2']),
              ([chunk(CHANGE,b'ignored')+init,init+live],['r1000','r2']),
              ([chunk(HDR,b'bad')],[]),([b'$'],[]),([b'$H\x04\x00xx'],[]),
              ([b'$Z\0\0'],[]),([None],[]),([init,None],[]),([init,init+chunk(DATA,b'x'*33)],[]),
              ([init,chunk(HDR,tiny+b'extra')],[]),([init,init+live+b'$Z\0\0'],['r1000','r32','r3']),
              ([*good,*good],['r1000','r3','t1500','c0','r6']),
              ([*good,None],['r1000','r3','t-80','r5'])]
        broken=[b'',b'X'*70,asf(size=0),asf(size=65537),asf(range(80)),asf((257,)),
                GUID[0]+bytes(14)+bytes(24), GUID[0]+bytes(14)+GUID[4]+struct.pack('<Q',24),
                GUID[0]+bytes(14)+GUID[3]+struct.pack('<Q',88)+bytes(60)+struct.pack('<HH',1,1)]
        both=[]
        tcp=[]
        for mode in ('stock','vive'):
            exe=observer(root/mode,d/mode,root/'link',args.cc,HERE/'client.c')
            checks=[history(exe,parts,ops) for parts,ops in rows]
            selected=checks[0][1][1][2]
            assert any('ffff:1:0 ffff:13:0 ffff:127:0 ' in x for x in selected),selected
            assert b'500041ff' in checks[0][0][1].replace(b'\n',b'') or b'500041' in checks[0][0][1]
            for data in [real,tiny,*broken]:
                checks.append(capture([exe,'header',str(len(data))],input=data))
            checks.append(inspect(root/mode/'ffmpeg',root/mode/'ffprobe',real,packets,local))
            if mode=='vive':
                zero,_=history(exe,good,['r0','r1'])
                assert b'read 0 \nread 1 30' in zero[1],zero
            tcp.append(tcp_check.check(exe,root/mode,mode,asf,local,real,packets))
            both.append(checks)
        for i,(stock,vive) in enumerate(zip(*both)):assert stock==vive,(i,stock,vive)
        for i,(stock,vive) in enumerate(zip(*tcp)):assert stock==vive,(i,stock,vive)
        print(f'{len(tcp[0])} MMST histories matched the reference, including every client wire command, stream selection, keepalives, media and decoded packet timelines.')
        print(f'{len(both[0])} MMSH/ASF histories matched stock including full ASF packets, seek rollback, selected streams, malformed chunks and FFmpeg/FFprobe on real muxed audio.')


if __name__=='__main__':main()
