"""Exercise HTTP and CONNECT through the original FFmpeg URL registrations."""
import argparse
import base64
from contextlib import contextmanager
import gzip
import hashlib
import os
from pathlib import Path
import re
import socketserver
import subprocess
import sys
import tempfile
from threading import Event, Thread
import zlib

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2]))
from avformat.protocols.check import capture, observer, verify_callbacks
from avformat.protocols.network.check import certificates
from avformat.protocols.http.build import AUTH_ROOTS, HTTP_ROOTS
from avformat.protocols.http.check_sessions import auth_cases, listen_cases, secure_proxy

DATA = b'Vive\x00HTTP\xff-range/response.'


@contextmanager
def endpoint(tls=None):
    class History(list):
        uploaded = Event()
    history = History()

    class Peer(socketserver.StreamRequestHandler):
        def handle(self):
            first = self.rfile.readline().strip().split(b' ')
            if len(first) != 3:
                return
            method, path, _ = first
            headers = {}
            while line := self.rfile.readline():
                if line in (b'\r\n', b'\n'):
                    break
                key, _, val = line.partition(b':')
                headers[key.lower()] = val.strip()
            auth = headers.get(b'authorization', b'')
            if auth.startswith(b'Digest '):
                fields = {k: v.strip(b'"') for k, v in re.findall(rb'(\w+)=("[^"]*"|[^, ]+)', auth)}
                def md5(*parts):
                    return hashlib.md5(b':'.join(parts)).hexdigest().encode()
                wanted = md5(md5(b'client', b'fixture', b'pass'), b'0123', fields[b'nc'],
                             fields[b'cnonce'], b'auth', md5(method, path))
                assert fields[b'response'] == wanted, fields
                auth = b'Digest verified'
            rec = (method, path, headers.get(b'range'), headers.get(b'cookie'), auth,
                   headers.get(b'proxy-authorization'), headers.get(b'x-fixture'))
            history.append(rec)
            if method == b'POST':
                self.wfile.write(b'HTTP/1.1 200 OK\r\nContent-Length: 0\r\n\r\n')
                chunks = []
                if headers.get(b'transfer-encoding') == b'chunked':
                    while line := self.rfile.readline():
                        n = int(line.strip(), 16)
                        if n == 0:
                            self.rfile.readline()
                            break
                        chunks.append(self.rfile.read(n))
                        assert self.rfile.read(2) == b'\r\n'
                else:
                    chunks.append(self.rfile.read(int(headers.get(b'content-length', b'0'))))
                history.append(('upload', tuple(chunks)))
                history.uploaded.set()
                return
            ordinary = b'HTTP/1.1 200 OK\r\nConnection: close\r\n'
            if method == b'CONNECT':
                if path.startswith(b'auth') and not headers.get(b'proxy-authorization'):
                    self.wfile.write(b'HTTP/1.1 407 Proxy Authentication Required\r\nProxy-Authenticate: Basic realm="fixture"\r\nContent-Length: 0\r\n\r\n')
                else:
                    self.wfile.write(b'HTTP/1.1 200 Connection established\r\n\r\n'+DATA)
                return
            if path.startswith(b'/keep'):
                self.wfile.write(b'HTTP/1.1 200 OK\r\nContent-Length: 5\r\n\r\n'+(b'first' if path == b'/keep1' else b'other'))
                self.wfile.flush()
                return self.handle()
            if path == b'/challenge-proxy' or path.startswith(b'http://'):
                if not headers.get(b'proxy-authorization'):
                    self.wfile.write(b'HTTP/1.1 407 Need proxy\r\nProxy-Authenticate: Basic realm="fixture"\r\nContent-Length: 0\r\n\r\n')
                else:
                    self.wfile.write(ordinary+b'Content-Length: 5\r\n\r\nproxy')
            elif path in (b'/gzip', b'/deflate', b'/badzip', b'/unknown'):
                coding = path[1:] if path != b'/badzip' else b'gzip'
                body = gzip.compress(DATA * 4096, mtime=0) if path == b'/gzip' else zlib.compress(DATA * 4096) if path == b'/deflate' else DATA
                self.wfile.write(ordinary+b'Content-Encoding: '+coding+b'\r\nContent-Length: '+str(len(body)).encode()+b'\r\n\r\n'+body)
            elif path == b'/retry' and sum(e[1] == path for e in history if len(e) > 2) == 1:
                self.wfile.write(b'HTTP/1.1 503 Busy\r\nRetry-After: 0\r\nContent-Length: 0\r\n\r\n')
            elif path == b'/long-line':
                self.wfile.write(ordinary+b'X-Long: '+b'z'*70000+b'\r\nContent-Length: 5\r\n\r\nfound')
            elif path == b'/resume' and sum(e[1] == path for e in history if len(e) > 2) == 1:
                self.wfile.write(ordinary+f'Content-Length: {len(DATA)}\r\nAccept-Ranges: bytes\r\n\r\n'.encode()+DATA[:5])
            elif path == b'/seek-fails' and headers.get(b'range') != b'bytes=0-':
                self.wfile.write(ordinary.replace(b'200 OK',b'503 no seek')+b'Content-Length: 0\r\n\r\n')
            elif path == b'/meta':
                self.wfile.write(ordinary+b"Content-Type: text/example; codecs=x\r\nIcy-Name: station\r\nIcy-Genre: jazz\r\nSet-Cookie: alive=x; path=/\r\nSet-Cookie: changed=first\r\nSet-Cookie: changed=second\r\nSet-Cookie: old=x; Expires=Wed, 10 Jun 1999 10:18:14 GMT\r\nContent-Length: 10\r\n\r\n0123456789")
            elif path == b'/redirect':
                self.wfile.write(b'HTTP/1.1 302 Found\r\nLocation: /payload\r\nSet-Cookie: a=b; path=/\r\nContent-Length: 0\r\n\r\n')
            elif path == b'/loop':
                self.wfile.write(b'HTTP/1.1 301 Moved\r\nLocation: /loop\r\nContent-Length: 0\r\n\r\n')
            elif path == b'/basic' and not auth:
                self.wfile.write(b'HTTP/1.1 401 Login\r\nWWW-Authenticate: Basic realm="fixture"\r\nContent-Length: 0\r\n\r\n')
            elif path == b'/digest' and not auth:
                self.wfile.write(b'HTTP/1.1 401 Login\r\nWWW-Authenticate: Digest realm="fixture", nonce="0123", qop="auth"\r\nContent-Length: 0\r\n\r\n')
            elif path.startswith(b'/status/'):
                self.wfile.write(b'HTTP/1.1 '+path[8:]+b' Fixture\r\nContent-Length: 0\r\n\r\n')
            elif path == b'/chunks':
                self.wfile.write(ordinary+b'Transfer-Encoding: chunked\r\n\r\n3;a=b\r\nabc\r\n\r\n0x4\r\ndefg\r\n0\r\n\r\n')
            elif path == b'/badchunk':
                self.wfile.write(ordinary+b'Transfer-Encoding: chunked\r\n\r\nffffffffffffffff\r\n')
            elif path == b'/short':
                self.wfile.write(ordinary+b'Content-Length: 77\r\n\r\nshort')
            elif path == b'/icy':
                payload = b'abc'+bytes([1])+b"StreamTitle='x';"+b'def'+bytes([0])+b'ghi'
                self.wfile.write(ordinary+b'icy-metaint: 3\r\nIcy-Name: fixture\r\n\r\n'+payload)
            else:
                lo, hi = 0, len(DATA)-1
                if match := re.fullmatch(rb'bytes=(\d+)-(\d*)', headers.get(b'range', b'')):
                    lo = int(match[1]); hi = min(hi, int(match[2])) if match[2] else hi
                body = DATA[lo:hi+1]
                self.wfile.write(f'HTTP/1.1 206 Partial Content\r\nContent-Range: bytes {lo}-{hi}/{len(DATA)}\r\nContent-Length: {len(body)}\r\nAccept-Ranges: bytes\r\nConnection: close\r\n\r\n'.encode()+body)

    class Server(socketserver.ThreadingTCPServer):
        daemon_threads = True
        def handle_error(self, request, client_address):
            if not isinstance(sys.exc_info()[1], (BrokenPipeError, ConnectionResetError)):
                super().handle_error(request, client_address)

    with Server(('127.0.0.1', 0), Peer) as server:
        if tls:
            server.socket = tls.wrap_socket(server.socket, server_side=True)
        thread = Thread(target=server.serve_forever, daemon=True)
        thread.start()
        try:
            yield f'127.0.0.1:{server.server_address[1]}', history
        finally:
            server.shutdown()
            thread.join()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('build', type=Path)
    parser.add_argument('--cc', default='clang')
    args = parser.parse_args()
    build = args.build.resolve()
    verify_callbacks(build, {'http': HTTP_ROOTS, 'httpauth': AUTH_ROOTS})
    has_zlib = '#define CONFIG_ZLIB 1' in (build / 'vive/config.h').read_text()
    with tempfile.TemporaryDirectory() as work:
        work = Path(work)
        tls = certificates(work)
        # SecureTransport imports the fixture's RSA key in PKCS#1 PEM form.
        subprocess.run(['openssl', 'rsa', '-traditional', '-in', work / 'key.pem', '-out', work / 'server-rsa.pem'],
                       check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        with endpoint() as (host, events), endpoint(tls) as (secure, tls_events):
            all_runs = []
            for mode in ('stock', 'vive'):
                exe = observer(build / mode, work / mode, build / 'link', args.cc)
                extended = observer(build / mode, work / (mode + '-session'), build / 'link', args.cc, HERE / 'observe.c')
                cases = [
                    (f'http://{host}/payload', 'r3', 'z', 's8', 'r5', 's99', 'r2'),
                    (f'http://{host}/chunks', 'r1', 'r9', 'r8', 'r1'),
                    (f'http://{host}/badchunk', 'r1'), (f'http://{host}/short', 'r8', 'r1'),
                    (f'http://{host}/icy', 'r15', 'r15', 'r15'),
                    (f'http://{host}/redirect', 'r7'), (f'http://{host}/loop', 'opt:max_redirects=2'),
                    (f'http://client:pass@{host}/basic', 'r4'), (f'http://client:pass@{host}/digest', 'r4'),
                    (f'http://{host}/payload', 'opt:headers=X-Fixture: test', 'opt:initial_request_size=5', 'r5', 'r7'),
                    (f'https://{secure}/payload', 'r4', 's12', 'r5'),
                    (f'httpproxy://{host}/tunnel:33', 'r3', 'r5'),
                    (f'httpproxy://client:pass@{host}/auth:44', 'r4'),
                    (f'http://{host}/upload', 'write', 'wone', 'wtwo', 'shutdown-write'),
                    (f'http://{host}/upload', 'opt:post_data=616263', 'r1'),
                    (f'http://{host}/retry', 'opt:reconnect_on_http_error=503', 'opt:reconnect_max_retries=1', 'r5'),
                    ('http://origin:pw@fixture.invalid/resource?x=1', f'opt:http_proxy=http://relay:key@{host}', 'r8'),
                    (f'http://{host}/payload', 'opt:cookies=a=1; path=/PAY\nb=2; domain=host.invalid\nc=3; path=/other\nd=4; domain=127.0.0.1\nf=x; expires=Thu, 1 Jan 1970 00:00:00 GMT', 'r2'),
                    *((f'http://{host}/{coding}', 'r3', 'r4', 'r100') for coding in ('gzip','deflate','badzip','unknown')),
                    *((f'http://{host}/status/{code}',) for code in (400, 401, 403, 404, 429, 479, 500)),
                ]
                cases += [(f'http://{host}/bypass', f'opt:http_proxy=http://{host}', 'r4'),
                          (f'http://{host}/long-line','r5','r1'),
                          (f'http://{host}/resume','opt:reconnect=1','opt:reconnect_max_retries=1', 'R12','r5'),
                          (f'http://{host}/seek-fails','r2','s15','r3','z')]
                runs = []
                for case in cases:
                    events.clear(); tls_events.clear()
                    events.uploaded.clear()
                    result = capture([exe, *case], timeout=15, env=dict(os.environ, no_proxy='other,*.0.0.1' if '/bypass' in case[0] else '', http_proxy=''))
                    if '/upload' in case[0]:
                        assert events.uploaded.wait(5), (case, events, result)
                    assert result[0] == 0, (case, result)
                    runs.append((result, list(events), list(tls_events)))
                for path, expected in [('payload', DATA), ('chunks', b'abcdefg'), ('icy', b'abcdefghi')]:
                    result = capture([build / mode / 'ffmpeg', '-v', 'quiet', '-f', 'data', '-i',
                                      f'http://{host}/{path}', '-map', '0', '-c', 'copy', '-f', 'data', 'pipe:1'], timeout=15)
                    assert result == (0, expected, b''), (mode, path, result)
                extended_cases = [('meta', f'http://{host}/meta'),
                                  ('reuse', f'http://{host}/keep1', f'http://{host}/keep2', f'https://{host}/keep3', 'http://example.invalid/keep4'),
                                  ('reuse', f'http://{host}/payload', f'http://{host}/again')]
                for items in extended_cases:
                    events.clear()
                    result = capture([extended, *items], timeout=15)
                    assert result[0] == 0, (items, result)
                    runs.append((result, list(events), []))
                runs.append(auth_cases(extended))
                runs.append(listen_cases(extended, work))
                runs.append(secure_proxy(exe, secure))
                if has_zlib:
                    for coding in ('gzip','deflate'):
                        result = capture([build / mode / 'ffmpeg','-v','quiet','-f','data','-i',f'http://{host}/{coding}',
                                          '-map','0','-c','copy','-f','data','pipe:1'],timeout=15)
                        assert result == (0, DATA*4096, b''), (mode, coding, len(result[1]))
                assert any(e[1] == b'http://fixture.invalid:80/resource?x=1' and e[5] == b'Basic '+base64.b64encode(b'relay:key') and e[4] == b'' for e in runs[16][1]), runs[16]
                assert runs[14][1][-1] == ('upload', (b'abc',)), runs[14]
                assert sum(e[1] == b'/retry' for e in runs[15][1]) == 2, runs[15]
                assert runs[len(cases)-4][1][0][1] == b'/bypass', runs[len(cases)-4]
                assert b'read 5 666f756e64' in runs[len(cases)-3][0][1]
                assert any(e[2] == b'bytes=5-' for e in runs[len(cases)-2][1]), runs[len(cases)-2]
                assert b'read 3 '+DATA[2:5].hex().encode() in runs[len(cases)-1][0][1], runs[len(cases)-1]
                assert runs[2][0][1].startswith(b'open 0') and b'read -' in runs[2][0][1]
                assert any(event[3] == b'a=b' for event in runs[5][1]), runs[5]
                assert runs[7][1][-1][4] == b'Basic '+base64.b64encode(b'client:pass')
                assert runs[8][1][-1][4] == b'Digest verified'
                all_runs.append(runs)
            for case, before, after in zip([*cases,*extended_cases,'authentication','server','secure proxy'], *all_runs, strict=True):
                assert before == after, (case, before, after)
        print(f'{len(cases)+len(extended_cases)} HTTP/HTTPS/CONNECT callback histories, auth responses, and listener traces matched. Both ffmpeg commands copied identity, chunked and ICY bodies. zlib={int(has_zlib)}')


if __name__ == '__main__':
    main()
