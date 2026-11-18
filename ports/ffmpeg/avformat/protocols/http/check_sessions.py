"""Observe persistent connections, authentication state, and server mode."""
from contextlib import contextmanager
import base64
import hashlib
import re
import os
import select
import socket
import socketserver
import ssl
from threading import Thread
import subprocess
import time

from avformat.protocols.check import capture


def auth_cases(exe):
    def md5(*values):
        return hashlib.md5(b':'.join(values)).hexdigest().encode()
    challenges = [
        ('Basic realm="my \\"realm\\""',), ('Digest realm="other", nonce="0123", qop="auth"',),
        ('Digest nonce="first", realm="other", algorithm=MD5-sess, qop="auth", opaque="hello", stale=true',),
        ('Digest nonce="first", realm="other", algorithm=MD5, qop="auth-int, auth"',),
        ('Digest nonce="first", realm="other", algorithm=SHA256',),
        ('Basic realm=first', 'Digest realm=other, nonce=N, qop="other, auth"', 'Basic realm=last'),
        ('Digest realm=other, nonce=N', 'update:nextnonce="second"'), ('NewScheme realm=ignored',),
    ]
    results = []
    for headers in challenges:
        args = [v for text in headers for v in (('Authentication-Info', text[7:]) if text.startswith('update:') else ('WWW-Authenticate', text))]
        ret, out, err = capture([exe, 'auth', 'client:p%61ss', '/resource?p=1', 'POST', *args])
        assert (ret, err) == (0, b''), (headers, ret, err)
        regular = []
        for line in out.splitlines():
            if b'Authorization: Digest ' in line:
                fields = {k:v.strip(b'"') for k,v in re.findall(rb'(\w+)=("[^"]*"|[^, ]+)', line)}
                nonce = fields[b'nonce']
                first = md5(b'client', fields[b'realm'], b'pass')
                if fields.get(b'algorithm') == b'MD5-sess':
                    first = md5(first, nonce, fields[b'cnonce'])
                parts = (fields[b'nc'], fields[b'cnonce'], b'auth') if fields.get(b'qop') else ()
                assert fields[b'response'] == md5(first, nonce, *parts, md5(b'POST', b'/resource?p=1')), (headers,line)
                line = re.sub(rb'(cnonce|response)="[a-f0-9]+"', rb'\1="verified"', line)
            regular.append(line)
        results.append(regular)
    return results


@contextmanager
def listener(command):
    with subprocess.Popen(command,stdout=subprocess.PIPE,stderr=subprocess.PIPE) as child:
        try:
            yield child
        finally:
            if child.poll() is None:
                child.kill()


def listen_cases(exe, work):
    recordings = []
    for scheme, mode, direction, request, reply in [
        ('http',1,'r',b'POST /listen HTTP/1.1\r\nContent-Length: 5\r\n\r\nhello',200),
        ('https',1,'r',b'POST /secure HTTP/1.1\r\nContent-Length: 5\r\n\r\nhello',200),
        ('http',1,'w',b'GET /single HTTP/1.1\r\n\r\n',200),
        ('http',1,'r',b'GET /wrong HTTP/1.1\r\n\r\n',400),
        ('http',2,'w',b'GET /multi HTTP/1.1\r\n\r\n',200),
        ('http',2,'w',b'GET /gone HTTP/1.1\r\n\r\n',404),
        ('http',2,'r',b'POST /bad NOPE\r\n\r\n',400),
    ]:
        with socket.socket() as slot:
            slot.bind(('127.0.0.1',0))
            address = slot.getsockname()
        cmd = [exe, 'serve', f'{scheme}://127.0.0.1:{address[1]}',str(mode),direction,str(reply)]
        if scheme == 'https':
            cmd.extend([work / 'cert.pem', work / 'server-rsa.pem'])
        with listener(cmd) as child:
            deadline = time.monotonic() + 10
            while True:
                try:
                    peer = socket.create_connection(address,timeout=3)
                    break
                except ConnectionRefusedError:
                    if child.poll() is not None or time.monotonic() > deadline:
                        raise
                    time.sleep(.01)
            if scheme == 'https':
                context = ssl.create_default_context(cafile=str(work / 'cert.pem'))
                peer = context.wrap_socket(peer, server_hostname='localhost')
            with peer:
                peer.sendall(request)
                response = bytearray()
                while chunk := peer.recv(65536): response.extend(chunk)
            out, err = child.communicate(timeout=5)
            assert (child.returncode, err) == (0,b''), (cmd,out,err)
            assert response.startswith(f'HTTP/1.1 {reply} '.encode()), (cmd,response,out)
            if direction == 'w' and reply == 200: assert b'5\r\nVive!\r\n0\r\n' in response
            if direction == 'r' and reply == 200: assert b'read 5 68656c6c6f' in out
            recordings.append((bytes(response),out))
    return recordings


def secure_proxy(exe, secure):
    """Forward one authenticated CONNECT to the local TLS fixture."""
    records = []
    password = b'Basic '+base64.b64encode(b'relay:key')
    target, port = secure.rsplit(':',1)

    class Tunnel(socketserver.StreamRequestHandler):
        def handle(self):
            command, authority, version = self.rfile.readline().strip().split()
            fields = {}
            while (line := self.rfile.readline()) not in (b'\r\n',b'\n',b''):
                key, _, value = line.partition(b':')
                fields[key.lower()] = value.strip()
            auth = fields.get(b'proxy-authorization')
            records.append((command,authority,auth,fields.get(b'authorization')))
            if authority.decode() != secure or command != b'CONNECT':
                return
            if auth != password:
                self.wfile.write(b'HTTP/1.1 407 Login\r\nProxy-Authenticate: Basic realm="relay"\r\nContent-Length: 0\r\n\r\n')
                return
            with socket.create_connection((target,int(port)),timeout=5) as upstream:
                self.wfile.write(b'HTTP/1.1 200 Connection established\r\n\r\n')
                peers = {upstream:self.request, self.request:upstream}
                try:
                    while ready := select.select(list(peers), [], [], 5)[0]:
                        for src in ready:
                            data = src.recv(65536)
                            if not data: return
                            peers[src].sendall(data)
                except (BrokenPipeError, ConnectionResetError):
                    pass

    with socketserver.ThreadingTCPServer(('127.0.0.1',0),Tunnel) as server:
        thread = Thread(target=server.serve_forever,daemon=True)
        thread.start()
        try:
            relay = f'http://relay:key@127.0.0.1:{server.server_address[1]}'
            observed = capture([exe,f'https://{secure}/payload','opt:http_proxy='+relay,'r5'], timeout=15,
                               env=dict(os.environ, http_proxy='', no_proxy=''))
        finally:
            server.shutdown()
            thread.join()
    assert observed[0] == 0 and b'read 5 5669766500' in observed[1], observed
    assert [r[2] for r in records] == [None,password] and all(r[3] is None for r in records), records
    return observed, records
