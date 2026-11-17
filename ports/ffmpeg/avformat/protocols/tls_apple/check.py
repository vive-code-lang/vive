"""Exercise Secure Transport as a client and server against local TLS peers."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import socket
import ssl
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2]))
from avformat.protocols.check import capture, observer, verify_callbacks
from avformat.protocols.tls_apple.build import ROOTS

MEDIA = b'SecureTransport\x00' + bytes(range(256)) * 113
ACK = b'received in full'


def certificates(work):
    def openssl(*args):
        subprocess.run(['openssl', *args], cwd=work, check=True,
                       stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    for ca in ('trusted', 'unrelated'):
        openssl('req','-x509','-newkey','rsa:2048','-nodes','-days','2','-sha256',
                '-subj',f'/CN={ca}', '-addext','basicConstraints=critical,CA:TRUE',
                '-addext','keyUsage=critical,keyCertSign,cRLSign','-keyout',ca+'.key','-out',ca+'.pem')
    openssl('req','-new','-newkey','rsa:2048','-nodes','-subj','/CN=localhost','-keyout','raw.key','-out','peer.csr')
    # SecItemImport accepts the traditional PKCS#1 private-key envelope.
    openssl('rsa','-in','raw.key','-traditional','-out','peer.key')
    (work/'extensions').write_text('basicConstraints=critical,CA:FALSE\nkeyUsage=critical,digitalSignature,keyEncipherment\n'
                                   'extendedKeyUsage=serverAuth,clientAuth\nsubjectAltName=DNS:localhost,IP:127.0.0.1\n')
    openssl('x509','-req','-in','peer.csr','-CA','trusted.pem','-CAkey','trusted.key',
            '-CAcreateserial','-days','2','-sha256','-extfile','extensions','-out','peer.pem')
    (work/'empty').write_bytes(b'')
    (work/'invalid').write_bytes(b'not a PEM file')
    peer = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
    peer.maximum_version = ssl.TLSVersion.TLSv1_2
    peer.load_cert_chain(work/'peer.pem', work/'peer.key')
    return peer


def clean(result, port):
    return (result[0], result[1], re.sub(rb'0x[0-9a-fA-F]+', b'ADDRESS', result[2]).replace(str(port).encode(), b'PORT'))


def server_receiving(raw, peer, action):
    if action == 'plain':
        raw.sendall(b'HTTP/1.0 400 no tls\r\n\r\n')
        return b''
    try:
        conn = peer.wrap_socket(raw, server_side=True)
    except (ssl.SSLError, ConnectionError):
        return b''
    with conn:
        if action in ('deny','peek'): return b''
        if action == 'send':
            # Deliver a single TLS record first in tiny fragments, then a record
            # larger than the reader's remaining request.
            for part in (MEDIA[:1], MEDIA[1:4], MEDIA[4:19], MEDIA[19:]):
                conn.sendall(part)
            data = b''
        elif action == 'roundtrip':
            conn.sendall(b'x')
            conn.sendall(b'yz')
            data = b''
            while len(data) < len(ACK):
                data += conn.recv(len(ACK) - len(data))
        else:
            data = b''
            while len(data) < len(MEDIA):
                part = conn.recv(len(MEDIA) - len(data))
                if not part: break
                data += part
        try: conn.unwrap().close()
        except (ssl.SSLError, ConnectionError, TimeoutError): pass
        return data


def client(run, peer, action):
    with socket.create_server(('127.0.0.1', 0)) as listener, ThreadPoolExecutor(1) as pool:
        listener.settimeout(15)
        port = listener.getsockname()[1]
        def accept():
            conn, _ = listener.accept()
            with conn:
                conn.settimeout(15)
                return server_receiving(conn, peer, action)
        future = pool.submit(accept)
        result = run(f'tls://127.0.0.1:{port}')
        return clean(result, port), future.result()


def listener(exe, work):
    with socket.create_server(('127.0.0.1', 0)) as reserved:
        port = reserved.getsockname()[1]
    env = dict(os.environ, http_proxy='', no_proxy='*')
    with subprocess.Popen([exe,f'tls://127.0.0.1:{port}', 'opt:listen=1',
                           'opt:cert_file='+str(work/'peer.pem'), 'opt:key_file='+str(work/'peer.key'),
                           'opt:tls_verify=0','opt:protocol_whitelist=tls,tcp,file', 'both','R6','wstate','r2'],
                          stdout=subprocess.PIPE,stderr=subprocess.PIPE,env=env) as proc:
        deadline = time.monotonic() + 15
        while True:
            try:
                conn = socket.create_connection(('127.0.0.1',port),timeout=5)
                break
            except ConnectionRefusedError:
                if proc.poll() is not None or time.monotonic() >= deadline:
                    raise AssertionError(('listener failed',proc.communicate(timeout=2)))
                time.sleep(0.01)
        context = ssl.create_default_context(cafile=str(work/'trusted.pem'))
        context.maximum_version = ssl.TLSVersion.TLSv1_2
        with conn, context.wrap_socket(conn,server_hostname='localhost') as client_tls:
            client_tls.sendall(b'ab')
            client_tls.sendall(b'cdef')
            received = b''
            while len(received) < 5: received += client_tls.recv(5 - len(received))
            client_tls.unwrap().close()
        out, err = proc.communicate(timeout=15)
        assert (received, proc.returncode) == (b'state',0) and b'read 6 616263646566' in out and b'write 5' in out, (out,err)
        return clean((proc.returncode,out,err), port)


def histories(exe, ffmpeg, peer, work):
    env = dict(os.environ, http_proxy='', no_proxy='*', VIVE_PROTOCOL_TEST_LOG='1')
    def callback(uri, opts, operations):
        return capture([exe,uri,'opt:protocol_whitelist=tls,tcp,file',*['opt:'+v for v in opts],*operations],
                       env=env,timeout=15)
    trace = []
    options = [
        ('roundtrip', ['tls_verify=0'], True),
        ('peek', ['tls_verify=1','ca_file='+str(work/'trusted.pem')], True),
        ('deny', ['tls_verify=1','ca_file='+str(work/'unrelated.pem')], False),
        ('deny', ['tls_verify=1','ca_file='+str(work/'trusted.pem'),'verifyhost=wrong.invalid'], False),
        ('deny', ['tls_verify=1'], False),
        ('deny', ['ca_file='+str(work/'empty')], False),
        ('deny', ['ca_file='+str(work/'invalid')], False),
        ('deny', ['ca_file='+str(work/'missing')], False),
        ('deny', ['cert_file='+str(work/'peer.pem'),'key_file='+str(work/'invalid')], False),
        ('plain', ['tls_verify=0'], False),
    ]
    for action, opts, ok in options:
        ops = ['both','R3','w'+ACK.decode(),'r2'] if action == 'roundtrip' else []
        record, received = client(lambda uri: callback(uri,opts,ops),peer,action)
        assert record[0] == 0 and ((b'open 0\n' in record[1]) == ok), (action,opts,record)
        if action == 'roundtrip':
            assert received == ACK and b'read 3 78797a' in record[1] and b'read -' in record[1], record
        trace.append(record)
    for action in ('send','receive'):
        def cli(uri):
            args = ['-nostdin','-v','error','-f','data']
            if action == 'send':
                args += ['-tls_verify','0','-i',uri,'-c','copy','-map','0','-f','data','pipe:1']
            else:
                args += ['-i','pipe:0','-c','copy','-map','0','-f','data','-tls_verify','0',uri]
            return capture([ffmpeg,*args],input=MEDIA if action == 'receive' else None,env=env,timeout=15)
        record, received = client(cli,peer,action)
        assert record == (0, MEDIA if action == 'send' else b'', b''), (action,record[0],record[2])
        if action == 'receive': assert received == MEDIA
        trace.append(record)
    trace.append(listener(exe, work))
    return trace


def callback_trace(build, work, mode, cc):
    target = build / mode
    cfg = (target / 'ffbuild/config.mak').read_text().splitlines()
    source = target / next(line.removeprefix('SRC_PATH=') for line in cfg if line.startswith('SRC_PATH='))
    binary = work / ('callbacks-' + mode)
    # Dead-strip the uncalled upstream functions; only the two actual socket
    # framework callbacks and their scripted URL reads/writes are in this probe.
    subprocess.run([cc, '-std=c17', '-Wno-deprecated-declarations', '-Wno-pointer-sign',
                    '-fvisibility=hidden', '-ffunction-sections', '-Wl,-dead_strip',
                    '-I', str(target), '-I', str(source), '-I', str(build/'link'), HERE/'callbacks.c',
                    *(['-L'+str(build/'link'), '-lvive_url_apple_tls'] if mode == 'vive' else []),
                    '-framework', 'Security', '-framework', 'CoreFoundation', '-o', binary], check=True)
    return subprocess.check_output([binary])


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('build',type=Path)
    p.add_argument('--cc',default=os.environ.get('CC','clang'))
    args=p.parse_args(); build=args.build.resolve()
    verify_callbacks(build,{'tls_securetransport':ROOTS})
    with tempfile.TemporaryDirectory() as name:
        work=Path(name); peer=certificates(work)
        both=[histories(observer(build/mode,work/mode,build/'link',args.cc),build/mode/'ffmpeg',peer,work)
              for mode in ('stock','vive')]
        for i,(want,got) in enumerate(zip(*both)):
            assert want == got,(i,want,got)
        reference, actual = [callback_trace(build,work,mode,args.cc) for mode in ('stock','vive')]
        assert reference == actual
        print(f'{len(both[0])} TLS histories and {len(reference.splitlines())} transport callback results matched, including CLI uploads/downloads, client/server handshakes, trust refusal and fragmented records.')


if __name__ == '__main__':
    main()
