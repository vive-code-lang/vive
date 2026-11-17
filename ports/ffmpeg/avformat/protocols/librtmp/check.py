"""Run FFmpeg's optional librtmp adapter against an independent peer."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import socket
import select
import ssl
import struct
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[2]))
from avformat.protocols.check import observer,verify_callbacks
from avformat.protocols.network.check import certificates
from avformat.protocols.rtmp.live import sample
from avformat.protocols.rtmp.packets.peer import Messages,audio,encode,exact,number,obj,rpc,rpc_prefix,status,text
from avformat.protocols.librtmp.build import ROOTS


def serve(sock,publish):
    sock.settimeout(7)
    c1=exact(sock,1537)
    assert c1[0]==3
    s1=bytes(1536)
    sock.sendall(b'\x03'+s1+c1[1:]);exact(sock,1536)
    reader=Messages(sock);events=[];media=[]
    def send(kind,data,channel=3,stream=0,stamp=0):
        sock.sendall(encode([(channel,kind,stamp,stream,data)],128))
    def get_text(raw,key):
        prefix=len(key).to_bytes(2,'big')+key+b'\x02'
        if prefix not in raw:return None
        at=raw.index(prefix)+len(prefix)
        n=int.from_bytes(raw[at:at+2],'big')
        return raw[at+2:at+2+n]
    while True:
        try:kind,stamp,data=reader.get()
        except (EOFError,ConnectionResetError,TimeoutError):break
        if kind==8:
            media.append((stamp,data));continue
        if kind!=20:continue
        name,txn=rpc_prefix(data)
        if name=='connect':
            fields=tuple(get_text(data,k) for k in (b'app',b'flashVer',b'pageUrl',b'swfUrl'))
            events.append((name,fields,b'alpha' in data))
            send(20,rpc('_result',txn,obj([(b'code',text(b'NetConnection.Connect.Success'))])))
        else:events.append((name,))
        if name=='createStream':send(20,rpc('_result',txn,number(1)))
        elif name=='publish':send(20,status('NetStream.Publish.Start'),stream=1)
        elif name=='play':
            send(20,status('NetStream.Play.Start'),stream=1)
            if publish is not None:
                for stamp,data in audio():send(8,data,4,1,stamp)
                send(20,status('NetStream.Play.Stop'),stream=1)
                sock.shutdown(socket.SHUT_WR)
        elif name=='seek':
            events[-1]=(name,struct.unpack('!d',data[-8:])[0])
    return events,media


def tunnel_server(peer, mode):
    bridge, service = socket.socketpair()
    with bridge, service, peer.makefile('rb') as requests, ThreadPoolExecutor(1) as inner:
        task = inner.submit(serve, service, mode)
        commands=[]
        responding=True
        try:
            while first := requests.readline():
                method,path,version=first.strip().split()
                fields={}
                while (line := requests.readline()) not in (b'\r\n',b''):
                    key,_,v=line.partition(b':');fields[key.lower()]=v.strip()
                payload=requests.read(int(fields[b'content-length']))
                op=path.split(b'/')[1]
                commands.append((method,op,fields.get(b'content-type')))
                if op==b'open':
                    answer=b'client\n'
                else:
                    if op==b'send':
                        bridge.sendall(payload)
                    answer=b'\x01'
                    if op!=b'close' and select.select([bridge],[],[],.015)[0]:
                        answer+=bridge.recv(65536)
                if responding:
                    try:
                        peer.sendall(b'HTTP/1.1 200 OK\r\nContent-Length: '+str(len(answer)).encode()+b'\r\n\r\n'+answer)
                    except (BrokenPipeError,ConnectionResetError):
                        responding=False
                if op==b'close':
                    break
        finally:
            bridge.shutdown(socket.SHUT_WR)
        events,media=task.result()
        assert commands and commands[0][1]==b'open' and any(cmd==b'send' for _,cmd,_ in commands),commands
        assert all(method==b'POST' and mime==b'application/x-fcs' for method,_,mime in commands)
        return events,media

def run(command,mode,tls,tunneled=False):
    with socket.create_server(('127.0.0.1',0)) as listener, ThreadPoolExecutor(1) as thread:
        listener.settimeout(8)
        def server():
            conn=listener.accept()[0]
            if tls:conn=tls.wrap_socket(conn,server_side=True)
            with conn:return tunnel_server(conn,mode) if tunneled else serve(conn,mode)
        future=thread.submit(server)
        scheme='rtmpt' if tunneled else 'rtmps' if tls else 'rtmp'
        url=f'{scheme}://127.0.0.1:{listener.getsockname()[1]}/live/audio'
        args=[url if a=='URL' else a for a in command]
        try:result=subprocess.run(args,capture_output=True,timeout=14)
        except subprocess.TimeoutExpired:
            future.result();raise
        try:
            recording=future.result()
        except Exception as error:
            raise AssertionError((args,result.returncode,result.stdout,result.stderr)) from error
        return (result.returncode,result.stdout),recording


def main():
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('build',type=Path);parser.add_argument('--cc',default='clang')
    args=parser.parse_args();build=args.build.resolve()
    verify_callbacks(build,{'librtmp':ROOTS})
    with tempfile.TemporaryDirectory() as scratch:
        work=Path(scratch);cert=certificates(work);cert.maximum_version=ssl.TLSVersion.TLSv1_2;file=work/'audio.flv';file.write_bytes(sample())
        expected=b''.join(data[1:] for stamp,data in audio())
        histories=[]
        for side in ('stock','vive'):
            exe=build/side/'ffmpeg'
            client=observer(build/side,work/side,build/'link',args.cc,HERE/'observe.c')
            profile=[]
            for secure in (None,cert):
                got,history=run([client,'URL'],None,secure)
                assert got[0]==0 and b'open 0' in got[1] and b'stream 1 fd 1' in got[1],(side,got,history)
                assert history[0][0]==('connect',(b'custom',b'ViveFixture',b'http://fixture.invalid/page',b'http://fixture.invalid/swf'),True),history
                assert [v[1] for v in history[0] if v[0]=='seek']==[2.0,1.0,0.0,314.0] or b'seek -1' in got[1], (got,history)
                profile.append((got,history))
                got,history=run([exe,'-nostdin','-v','quiet','-analyzeduration','1','-probesize','32','-f','flv','-i','URL','-map','0:a','-frames:a','15','-c','copy','-f','data','pipe:1'],False,secure)
                assert got==(0,expected),(side,got[0],len(got[1]),history[0])
                profile.append((got,history))
                got,history=run([exe,'-nostdin','-v','quiet','-f','flv','-i',file,'-map','0:a','-c','copy','-f','flv','URL'],True,secure)
                assert got==(0,b'') and history[1]==audio(),(side,got,history[0],len(history[1]))
                profile.append((got,history))
            got,history=run([exe,'-nostdin','-v','quiet','-f','flv','-i',file,'-map','0:a','-c','copy','-f','flv','URL'],True,None,tunneled=True)
            assert got==(0,b'') and history[1]==audio(),(side,got,history[0])
            profile.append((got,history))
            histories.append(profile)
        assert histories[0]==histories[1]
    print('librtmp stock and Surface matched on options, pause/seek callbacks, RTMP and RTMPS play/publish, RTMPT publishing, and 13,230 PCM bytes.')


if __name__=='__main__':
    main()
