"""Use independent local TLS peers to exercise the registered libtls callbacks."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import socket
import ssl
import subprocess
import sys
import tempfile
import time

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[2]))
from avformat.protocols.check import capture, observer, verify_callbacks
from avformat.protocols.tls_libtls.build import ROOTS
from avformat.protocols.tls.check import cli_copy, PAYLOAD


def run_client(exe, ctx, options=(), *, allow=True, plain=False):
    with socket.create_server(('127.0.0.1',0)) as server, ThreadPoolExecutor(1) as pool:
        server.settimeout(10)
        def send():
            conn,_=server.accept()
            with conn:
                conn.settimeout(10)
                try:
                    if plain:
                        conn.recv(4096);conn.sendall(b'cleartext peer');return b''
                    with ctx.wrap_socket(conn,server_side=True) as tls:
                        data=tls.recv(6)
                        if data:
                            for part in (b'hello',b'-',b'world'): tls.sendall(part)
                        return data
                except (ssl.SSLError, OSError): return b''
        peer=pool.submit(send)
        result=capture([exe,'client',f'tls://localhost:{server.getsockname()[1]}',*options],
                       env=dict(os.environ,http_proxy='',no_proxy=''),timeout=10)
        sent=peer.result()
    if allow:
        assert result[0]==0 and b'read 11 68656c6c6f2d776f726c64' in result[1] and sent==b'client',result
    else:
        assert result[0]==0 and not sent and b'read 11' not in result[1],result
    return result


def run_server(exe, cert, key):
    with socket.socket() as pick:
        pick.bind(('127.0.0.1',0));port=pick.getsockname()[1]
    trust=ssl.create_default_context(cafile=str(cert))
    with ThreadPoolExecutor(1) as pool:
        proc=pool.submit(capture,[exe,'server',f'tls://127.0.0.1:{port}',f'cert_file={cert}',f'key_file={key}'],
                         env=dict(os.environ,http_proxy='',no_proxy=''),timeout=10)
        deadline=time.monotonic()+8
        while time.monotonic()<deadline:
            try:
                conn=socket.create_connection(('127.0.0.1',port),timeout=.5)
                break
            except ConnectionRefusedError:time.sleep(.01)
        else: raise AssertionError(('listener did not bind',proc.done()))
        with conn,trust.wrap_socket(conn,server_hostname='localhost') as tls:
            for part in (b'cli',b'ent'):tls.sendall(part)
            chunks=bytearray()
            while len(chunks)<11:chunks.extend(tls.recv(11-len(chunks)))
            assert chunks==b'hello-world'
        result=proc.result()
    assert result[0]==0 and b'read 6 636c69656e74' in result[1] and b'write 11' in result[1],result
    return result


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('build',type=Path)
    p.add_argument('--cc',default=os.environ.get('CC','clang'));args=p.parse_args()
    root=args.build.resolve()
    verify_callbacks(root,{'tls_libtls':ROOTS})
    with tempfile.TemporaryDirectory() as temp:
        d=Path(temp);cert, key=d/'cert.pem',d/'key.pem'
        subprocess.run(['openssl','req','-x509','-newkey','rsa:2048','-nodes','-days','1','-subj','/CN=localhost',
                        '-addext','subjectAltName=DNS:localhost','-out',cert,'-keyout',key],check=True,
                        stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL)
        ctx=ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER);ctx.load_cert_chain(cert,key)
        histories=[]
        for mode in ('stock','vive'):
            exe=observer(root/mode,d/mode,root/'link',args.cc,HERE/'peer.c')
            cases=[run_client(exe,ctx),run_client(exe,ctx,['tls_verify=1','ca_file='+str(cert)]),
                   run_client(exe,ctx,['tls_verify=1'],allow=False),
                   run_client(exe,ctx,['tls_verify=1','ca_file='+str(cert),'verifyhost=wrong.invalid'],allow=False),
                   run_client(exe,ctx,plain=True,allow=False),
                   run_client(exe,ctx,['key_file='+str(d/'missing')],allow=False),
                   run_client(exe,ctx,['ca_file='+str(d/'missing')],allow=False),
                   run_server(exe,cert,key)]
            whole=cli_copy(root/mode/'ffmpeg',ctx)
            assert whole==(0,PAYLOAD),whole
            cases.append(whole);histories.append(cases)
        for index,(control,vive) in enumerate(zip(*histories)):assert control==vive,(index,control,vive)
        print(f'{len(histories[0])} stock and checked libtls histories matched, including trusted and rejected clients, streamed CLI and bidirectional server handshakes.')


if __name__=='__main__': main()
