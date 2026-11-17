"""Exercise RTMP authentication and SWF challenges against loopback peers."""
import argparse
import base64
from concurrent.futures import ThreadPoolExecutor
import hashlib
import hmac
from pathlib import Path
import re
import socket
import subprocess
import sys
import tempfile
from urllib.parse import parse_qs
import zlib

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[2]))
from avformat.protocols.rtmp.packets.peer import (
    Messages, PLAYER, audio, encode, handshake, number, obj, rpc, rpc_prefix, status, text,
)


def send(sock,kind,body,*,channel=3,stamp=0,stream=0):
    sock.sendall(encode([(channel,kind,stamp,stream,body)],128))


def md5(s):
    return hashlib.md5(s).digest()


def auth_trial(exe,mode):
    descriptions=[f'code=403 need auth authmod={mode} ',
                  f'authmod={mode} ?reason=needauth&user=client&salt=salt&opaque=opq&challenge=server&nonce=nonce',
                  f'authmod={mode} ?reason=authfailed']
    def serve(listener):
        apps=[]
        for desc in descriptions:
            with listener.accept()[0] as sock:
                sock.settimeout(7)
                assert handshake(sock,'plain',False)
                kind,timestamp,payload=Messages(sock).get()
                assert kind==20
                name,seq=rpc_prefix(payload)
                assert name=='connect'
                key=b'\x00\x03app\x02';at=payload.index(key)+len(key)
                size=int.from_bytes(payload[at:at+2],'big')
                apps.append(payload[at+2:at+2+size].decode())
                send(sock,20,rpc('_error',seq,obj([(b'description',text(desc.encode()))])))
        return apps
    with socket.create_server(('127.0.0.1',0)) as sock,ThreadPoolExecutor(1) as threads:
        sock.settimeout(8);p=threads.submit(serve,sock)
        url=f'rtmp://client:pass@127.0.0.1:{sock.getsockname()[1]}/live/audio'
        output=subprocess.run([exe,'-nostdin','-v','quiet','-f','flv','-i',url,'-f','data','pipe:1'],capture_output=True,timeout=12)
        apps=p.result()
    assert output.returncode!=0 and apps[:2]==['live',f'live?authmod={mode}&user=client'],(mode,apps,output)
    values={k:v[0].encode() for k,v in parse_qs(apps[2].partition('?')[2]).items()}
    if mode=='adobe':
        challenge=values['challenge']
        assert re.fullmatch(rb'[0-9a-f]{8}',challenge)
        expected=base64.b64encode(md5(base64.b64encode(md5(b'clientsaltpass'))+b'opq'+challenge))
        assert values['opaque']==b'opq'
    else:
        cn=values['cnonce'];assert re.fullmatch(rb'[0-9a-f]{8}',cn)
        first=md5(b'client:live:pass').hex().encode()
        second=md5(b'publish:/live/_definst_').hex().encode()
        expected=md5(b':'.join((first,b'nonce',b'00000001',cn,b'auth',second))).hex().encode()
        assert values['nc']==b'00000001'
    assert values['response'].replace(b' ',b'+')==expected,(apps,values,expected)
    return output.returncode


def swf_trial(exe,path,original,works):
    def serve(listener):
        with listener.accept()[0] as sock:
            sock.settimeout(7)
            if not works:
                assert sock.recv(1)==b''
                return []
            assert handshake(sock,'signed-high',False)
            reader=Messages(sock);proof=[]
            while True:
                kind,stamp,data=reader.get()
                if kind==4 and data.startswith(b'\x00\x1b'):
                    proof.append(data);continue
                if kind!=20:continue
                name,seq=rpc_prefix(data)
                if name=='connect':
                    send(sock,4,b'\x00\x1a',channel=2)
                    send(sock,20,rpc('_result',seq,obj([(b'code',text(b'NetConnection.Connect.Success'))])))
                elif name=='createStream':send(sock,20,rpc('_result',seq,number(1)))
                elif name=='getStreamLength':send(sock,20,rpc('_result',seq,number(.15)))
                elif name=='play':
                    send(sock,20,status('NetStream.Play.Start'),stream=1)
                    for stamp,body in audio():send(sock,8,body,channel=4,stamp=stamp,stream=1)
                    send(sock,20,status('NetStream.Play.Stop'),stream=1)
                    sock.shutdown(socket.SHUT_WR)
                    try:
                        while sock.recv(4096):
                            pass
                    except (TimeoutError, ConnectionResetError):
                        pass
                    return proof
    with socket.create_server(('127.0.0.1',0)) as sock,ThreadPoolExecutor(1) as threads:
        sock.settimeout(8);fixture=threads.submit(serve,sock)
        url=f'rtmp://127.0.0.1:{sock.getsockname()[1]}/live/audio'
        command=[exe,'-nostdin','-v','quiet','-rtmp_swfverify',str(path),'-protocol_whitelist','rtmp,tcp,file',
                 '-analyzeduration','1','-probesize','32','-f','flv','-i',url,'-map','0:a','-frames:a','15','-c','copy','-f','data','pipe:1']
        try:
            child=subprocess.run(command,capture_output=True,timeout=12)
        except subprocess.TimeoutExpired:
            fixture.result()
            raise
        observed=fixture.result()
    if not works:
        assert child.returncode!=0 and not child.stdout and not observed
        return
    challenge=bytes((i*73+i//16)&255 for i in range(1504,1536))
    digest=hmac.digest(PLAYER,original,'sha256')
    n=len(original).to_bytes(4,'big')
    expected=b'\x00\x1b\x01\x01'+n+n+hmac.digest(challenge,digest,'sha256')
    assert observed==[expected],(path,observed,expected)
    assert child.returncode==0 and child.stdout==b''.join(body[1:] for _,body in audio()),(path,child.returncode,len(child.stdout))


def main():
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('build',type=Path)
    args=parser.parse_args();build=args.build.resolve()
    with tempfile.TemporaryDirectory() as scratch:
        root=Path(scratch);data=b'Vive-SWF-fixture\0'*2048
        size=(8+len(data)).to_bytes(4,'little');fws=b'FWS\x08'+size+data
        plain=root/'plain.swf';plain.write_bytes(fws)
        compressed=root/'packed.swf';compressed.write_bytes(b'CWS\x08'+size+zlib.compress(data))
        tiny=root/'short.swf';tiny.write_bytes(b'CW')
        for name in ('stock','vive'):
            exe=build/name/'ffmpeg'
            for mode in ('adobe','llnw'):auth_trial(exe,mode)
            z='#define CONFIG_ZLIB 1' in (build/name/'config.h').read_text()
            for path,works in [(plain,True),(compressed,z),(tiny,False)]:swf_trial(exe,path,fws,works)
            print(f'{name} Adobe and Limelight reconnects verified against independent digests. SWF token, invalid file, and compressed-player behavior matched (zlib={int(z)}).',flush=True)


if __name__=='__main__':
    main()
