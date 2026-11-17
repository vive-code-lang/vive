"""Exercise SCTP records, stream metadata and the FFmpeg URL on a real SCTP kernel."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import errno
import os
from pathlib import Path
import socket
import struct
import subprocess
import sys
import tempfile
import time

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[2]))
from avformat.protocols.check import capture, observer, verify_callbacks
from avformat.protocols.sctp.build import ROOTS

SCTP=132
SNDRCV=1
EVENTS=11
INFO=struct.Struct('=HHH2xIIIIII')


def native():
    s=socket.socket(socket.AF_INET,socket.SOCK_STREAM,SCTP)
    s.settimeout(10)
    s.setsockopt(SCTP,EVENTS,b'\x01'+bytes(13))
    return s


def send(peer,stream,data):
    info=INFO.pack(stream,0,0,0,0,0,0,0,0)
    assert peer.sendmsg([data],[(SCTP,SNDRCV,info)],socket.MSG_EOR)==len(data)


def receive(peer):
    data,control,_,_=peer.recvmsg(1024,socket.CMSG_SPACE(INFO.size))
    stream=next((INFO.unpack_from(info)[0] for lvl,kind,info in control if lvl==SCTP and kind==SNDRCV),None)
    return stream,data


def from_client(exe,tagged,action='client'):
    with native() as listener:
        listener.bind(('127.0.0.1',0));listener.listen()
        uri=f'sctp://127.0.0.1:{listener.getsockname()[1]}?max_streams={6 if tagged else 0}'
        proc=subprocess.Popen([exe,action,uri,str(int(tagged))],stdout=subprocess.PIPE,stderr=subprocess.PIPE,bufsize=0)
        with proc:
            sock,_=listener.accept()
            with sock:
                prefix=proc.stdout.readline()
                assert prefix==b'open 0\n',prefix
                if action=='short':
                    rest,error=proc.communicate(timeout=10)
                    return (proc.returncode,prefix+rest,error),None
                prefix+=proc.stdout.readline()
                wrote=proc.stdout.readline()
                assert wrote.startswith(b'write '),wrote
                count=int(wrote.split()[1])
                observed=receive(sock) if count>=0 else (None,b'')
                send(sock,4 if tagged else 0,b'reply')
                rest,error=proc.communicate(timeout=10)
                result=(proc.returncode,prefix+wrote+rest,error)
                assert result[0]==0 and (b'00047265706c79' if tagged else b'7265706c79') in result[1],result
                return result,observed


def to_server(exe,tagged):
    with native() as reserve:
        reserve.bind(('127.0.0.1',0));port=reserve.getsockname()[1]
    uri=f'sctp://127.0.0.1:{port}?listen=1&listen_timeout=4000&max_streams={6 if tagged else 0}'
    with ThreadPoolExecutor(1) as pool:
        response=pool.submit(capture,[exe,'server',uri,str(int(tagged))],timeout=10)
        deadline=time.monotonic()+5
        while time.monotonic()<deadline:
            peer=native()
            try:
                peer.connect(('127.0.0.1',port))
                break
            except ConnectionRefusedError:
                peer.close(); time.sleep(.01)
        else: raise AssertionError(('listener refused',response.done()))
        with peer:
            send(peer,4 if tagged else 0,b'reply')
            got=receive(peer)
        result=response.result()
    assert result[0]==0,(got,result)
    return result,got


def cli(ffmpeg):
    payload=bytes(range(253))*83
    with native() as listener,ThreadPoolExecutor(1) as pool:
        listener.bind(('127.0.0.1',0));listener.listen()
        def receive_all():
            conn,_=listener.accept()
            with conn:
                data=bytearray()
                while len(data)<len(payload):
                    chunk=conn.recv(len(payload)-len(data))
                    if not chunk:break
                    data.extend(chunk)
                return bytes(data)
        done=pool.submit(receive_all)
        result=capture([ffmpeg,'-v','error','-f','data','-i','pipe:0','-map','0','-c','copy','-f','data',
                        f'sctp://127.0.0.1:{listener.getsockname()[1]}'],input=payload,timeout=10)
        observed=done.result()
    assert result==(0,b'',b'') and observed==payload,(result,len(observed))
    return result,observed


def cli_read(ffmpeg):
    payload=bytes(range(137))*87
    with native() as listener,ThreadPoolExecutor(1) as pool:
        listener.bind(('127.0.0.1',0));listener.listen()
        def transmit():
            peer,_=listener.accept()
            with peer:
                peer.sendall(payload)
                peer.shutdown(socket.SHUT_WR)
        sent=pool.submit(transmit)
        result=capture([ffmpeg,'-v','error','-f','data','-i',
                        f'sctp://127.0.0.1:{listener.getsockname()[1]}',
                        '-map','0','-c','copy','-f','data','pipe:1'],timeout=10)
        sent.result()
    assert result==(0,payload,b''),(result[0],len(result[1]),result[2])


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('build',type=Path)
    p.add_argument('--cc',default=os.environ.get('CC','clang'));args=p.parse_args()
    root=args.build.resolve();verify_callbacks(root,{'sctp':ROOTS})
    with tempfile.TemporaryDirectory() as tmp:
        both=[]
        for mode in ('stock','vive'):
            exe=observer(root/mode,Path(tmp)/mode,root/'link',args.cc,HERE/'peer.c')
            rows=[fn(exe,t) for fn in (from_client,to_server) for t in (False,True)]
            for spec in ('sctp://127.0.0.1:0','sctp://127.0.0.1:99999','sctp://127.0.0.1:1',
                         'sctp://127.0.0.1:1?max_streams=50000','sctp://127.0.0.1:1?listen=invalid'):
                val=capture([exe,'client',spec,'0'],timeout=5)
                assert val[0]==0 and b'open -' in val[1],val
                rows.append(val)
            rows.append(cli(root/mode/'ffmpeg'));both.append(rows)
            if mode=='vive':
                cli_read(root/mode/'ffmpeg')
                # The reference writes two stream-ID bytes into a smaller caller buffer.
                result,_=from_client(exe,True,'short')
                assert f'short {-errno.EINVAL} canary c7d8'.encode() in result[1],result
                with native() as occupied:
                    occupied.bind(('127.0.0.1',0));occupied.listen()
                    val=capture([exe,'leaks',f'sctp://127.0.0.1:{occupied.getsockname()[1]}?listen=1','0'],timeout=5)
                    assert val==(0,b'leaked 0\n',b''),val
        for i,(ref,got) in enumerate(zip(*both)):
            if i in (1,3):
                assert got[1]==(3,b'ping') and b'write 4' in got[0][1],got
                if ref[1]==(None,b''):
                    # The original sender exposes an expired ancillary buffer to
                    # sendmsg. Optimized clang can return EINVAL on valid streams.
                    assert b'write -' in ref[0][1],ref
                    import re
                    same=lambda data:re.sub(rb'write -?\d+',b'write N',data)
                    assert same(ref[0][1])==same(got[0][1]),(ref,got)
                    continue
            assert ref==got,(i,ref,got)
        print(f'{len(both[0])} real SCTP histories checked both listener directions, tagged records, errors and CLI bytes. The kernel received the checked tag and payload; a finite inbound FFmpeg stream reached EOF, and short reads and failed listens preserved storage and descriptors.')


if __name__=='__main__':main()
