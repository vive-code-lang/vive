"""Compare shared TLS routing and certificate input with the pinned FFmpeg build."""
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

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2]))
from avformat.protocols.check import capture, observer, verify_callbacks
from avformat.protocols.tls.build import ROOTS

PAYLOAD = b'permitted TLS media\0' + bytes(range(255)) * 8


def peer(exe, scheme='tcp', *, host='127.0.0.1', options=(), query='', proxy=False, env=None):
    family = socket.SOCK_DGRAM if scheme == 'udp' else socket.SOCK_STREAM
    with socket.socket(socket.AF_INET, family) as listener, ThreadPoolExecutor(1) as pool:
        listener.bind(('127.0.0.1', 0))
        listener.settimeout(10)
        port = listener.getsockname()[1]
        if scheme == 'tcp': listener.listen()
        def accept():
            if scheme == 'udp':
                message, client = listener.recvfrom(8192)
                listener.sendto(b'XYZ', client)
                return message
            sock, _ = listener.accept()
            with sock:
                sock.settimeout(10)
                if proxy:
                    stream = sock.makefile('rb')
                    header = stream.readline()
                    while True:
                        line = stream.readline()
                        if line in (b'', b'\r\n'): break
                    assert header == b'CONNECT media.invalid:443 HTTP/1.1\r\n', header
                    sock.sendall(b'HTTP/1.1 200 connected\r\n\r\n')
                    message = stream.read(3)
                    stream.close()
                else:
                    message = sock.recv(3, socket.MSG_WAITALL)
                sock.sendall(b'XYZ')
                return message
        done = pool.submit(accept)
        settings = dict(os.environ, http_proxy='', no_proxy='') | (env or {})
        uri = f'tls://{host}:{port}{query}'
        if proxy:
            settings['http_proxy'] = f'http://127.0.0.1:{port}'
            uri = 'tls://media.invalid:443'
        result = capture([exe,scheme,uri,*options],env=settings,timeout=10)
        assert done.result() == b'abc' and result[0] == 0 and b'io 3 3 58595a\n' in result[1], result
        return result


def listen(exe, datagram):
    with socket.socket(socket.AF_INET,socket.SOCK_DGRAM if datagram else socket.SOCK_STREAM) as reserve:
        reserve.bind(('127.0.0.1',0))
        port = reserve.getsockname()[1]
    env = dict(os.environ,http_proxy='',no_proxy='')
    with ThreadPoolExecutor(1) as pool:
        call = pool.submit(capture, [exe,'udp' if datagram else 'tcp',f'tls://127.0.0.1:{port}','listen=1',
                                    *(['datagram_mtu=1200'] if datagram else [])],env=env,timeout=10)
        if datagram:
            with socket.socket(socket.AF_INET,socket.SOCK_DGRAM) as sock:
                while not call.done():
                    sock.sendto(b'XYZ',('127.0.0.1',port))
                    time.sleep(.01)
        else:
            while not call.done():
                try:
                    sock = socket.create_connection(('127.0.0.1',port),timeout=.2)
                    break
                except OSError:
                    time.sleep(.01)
            else:
                raise AssertionError(call.result())
            with sock:
                assert sock.recv(3,socket.MSG_WAITALL) == b'abc'
                sock.sendall(b'XYZ')
        result=call.result()
        assert result[0] == 0 and b'58595a' in result[1],result
        return result


def cli_copy(cli, context, *, trusted=False, ca=None, peer_wait=False):
    with socket.create_server(('127.0.0.1',0)) as server, ThreadPoolExecutor(1) as pool:
        server.settimeout(10)
        def send():
            conn,_=server.accept()
            with conn:
                conn.settimeout(10)
                try:
                    with context.wrap_socket(conn,server_side=True) as tls:
                        tls.sendall(PAYLOAD)
                        # A unidirectional sender can deliver close_notify and finish
                        # without waiting for the client to close its side.
                        if not peer_wait: tls.setblocking(False)
                        try: tls.unwrap()
                        except (OSError,ssl.SSLError): pass
                except (OSError, ssl.SSLError):
                    pass
        done=pool.submit(send)
        opts=['-tls_verify','1' if trusted else '0']
        if ca: opts.extend(['-ca_file',str(ca)])
        ret=capture([cli,'-v','error','-protocol_whitelist','tls,tcp','-f','data',*opts,'-i',
                     f'tls://localhost:{server.getsockname()[1]}','-map','0','-c','copy','-f','data','pipe:1'],
                    env=dict(os.environ,http_proxy='',no_proxy=''),timeout=10)
        done.result()
        return ret[0],ret[1]


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('build',type=Path)
    parser.add_argument('--cc',default=os.environ.get('CC','clang'))
    args=parser.parse_args()
    root=args.build.resolve()
    verify_callbacks(root,{'tls':ROOTS})
    with tempfile.TemporaryDirectory() as temp:
        work=Path(temp); file=work/'material'
        file.write_bytes(b'BEGIN\x00rest\n' + b'A' * 15000 + b'END\n')
        cert,key=work/'cert.pem',work/'key.pem'
        subprocess.run(['openssl','req','-x509','-newkey','rsa:2048','-nodes','-days','1','-subj','/CN=localhost',
                        '-addext','subjectAltName=DNS:localhost,IP:127.0.0.1','-out',cert,'-keyout',key],
                       check=True,stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL)
        ctx=ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER);ctx.load_cert_chain(cert,key)
        histories=[]
        for mode in ('stock','vive'):
            q=root/mode; exe=observer(q,work/mode,root/'link',args.cc,HERE/'client.c')
            runs=[peer(exe),peer(exe,host='localhost',options=('verifyhost=example.test',)),
                  peer(exe,query='?listen=0'),peer(exe,proxy=True),
                  peer(exe,env={'http_proxy':'http://127.0.0.1:1','no_proxy':'127.0.0.1'}),
                  peer(exe,options=('http_proxy=unsupported://a',),env={'http_proxy':'http://127.0.0.1:1'}),
                  peer(exe,'udp',options=('datagram_mtu=1200',),env={'http_proxy':'http://127.0.0.1:1'}),
                  listen(exe,False),listen(exe,True)]
            for opts in [('whitelist=data',),()]:
                uri='tls://127.0.0.1:1' + ('?tls_verify=unsupported' if not opts else '')
                result=capture([exe,'tcp',uri,*opts],env=dict(os.environ,http_proxy='',no_proxy=''),timeout=10)
                assert result[0]==0 and b'route -' in result[1],result
                runs.append(result)
            for url,size in [(str(file),32768),(str(file),20),('data:,hello',20),('data:,',16),(str(work/'absent'),64),
                             ('pipe:0',64)]:
                result=capture([exe,'material',str(size),url],input=b'X\0Y\n' if url=='pipe:0' else None,timeout=10)
                assert result[0]==0,result
                if url=='data:,hello': assert b'7072656669783a68656c6c6f' in result[1],result
                runs.append(result)
            direct=cli_copy(q/'ffmpeg',ctx)
            assert direct==(0,PAYLOAD),direct
            runs.append(direct)
            rejected=cli_copy(q/'ffmpeg',ctx,trusted=True)
            # Some backends negotiate on the first read. FFmpeg can finish an empty
            # data stream with status zero; the peer must still deliver no media.
            assert not rejected[1],rejected
            runs.append(rejected)
            verified=cli_copy(q/'ffmpeg',ctx,trusted=True,ca=cert)
            assert verified == (0,PAYLOAD),verified
            runs.append(verified)
            histories.append(runs)
        for i,(stock,vive) in enumerate(zip(*histories)):assert stock==vive,(i,stock,vive)
        print(f'{len(histories[0])} TLS transport and certificate histories matched, including TCP, UDP, listeners, CONNECT, proxy bypass, certificate trust and real FFmpeg streams.')


if __name__=='__main__':
    main()
