"""Exercise FFmpeg's supported socket protocols against controlled local peers."""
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
from avformat.protocols.check import capture, observer

PAYLOAD = b'local-peer\x00\xff\r\nend'


def certificates(work):
    cert, key = work / 'cert.pem', work / 'key.pem'
    subprocess.run(['openssl', 'req', '-x509', '-newkey', 'rsa:2048', '-nodes', '-days', '1',
                    '-subj', '/CN=localhost', '-out', cert, '-keyout', key], check=True,
                   stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    context = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
    context.load_cert_chain(cert, key)
    return context


def gopher(run, context=None, *, cli=False):
    observations = []
    scheme = 'gophers' if context else 'gopher'
    cases = [('/s/test', b'/test\r\n'), ('/9/a?b=1', b'/a?b=1\r\n'), ('/;/a', b'/a\r\n'),
             ('/</a', b'/a\r\n'), ('/5/a', b'/a\r\n'), ('/1/reject', b''), ('/s', b''),
             ('', b''), ('/s/' + 'x' * 1500, b'/' + b'x' * 1020 + b'\r\n')]
    for path, wanted in (cases[:1] if cli else cases):
        with socket.create_server(('127.0.0.1', 0)) as sock, ThreadPoolExecutor(1) as pool:
            sock.settimeout(15)
            def serve():
                conn, _ = sock.accept()
                with conn:
                    conn.settimeout(15)
                    with context.wrap_socket(conn, server_side=True) if context else conn as peer:
                        actual = bytearray()
                        while len(actual) < len(wanted) or not wanted:
                            chunk = peer.recv(4096)
                            if not chunk:
                                break
                            actual.extend(chunk)
                        if wanted:
                            peer.sendall(PAYLOAD)
                            if context:
                                try:
                                    peer.unwrap()
                                except (ssl.SSLEOFError, ConnectionResetError, BrokenPipeError):
                                    # A callback client may close immediately after its last read.
                                    pass
                        return bytes(actual)
            peer = pool.submit(serve)
            uri = f'{scheme}://127.0.0.1:{sock.getsockname()[1]}{path}'
            result = run(uri, wanted != b'')
            actual = peer.result()
            assert actual == wanted, (scheme, path, actual, wanted)
            assert result[0] == 0, result
            if cli:
                assert result == (0, PAYLOAD, b''), result
            elif wanted:
                assert b'read 3 6c6f63\n' in result[1], result
            else:
                assert b'open -' in result[1], result
            observations.append(result)
    return observations


def unix(exe, work):
    path = work / 'stream'
    records = []
    with socket.socket(socket.AF_UNIX, socket.SOCK_STREAM) as server, ThreadPoolExecutor(1) as pool:
        server.bind(str(path))
        server.listen()
        server.settimeout(15)
        def serve():
            conn, _ = server.accept()
            with conn:
                conn.sendall(PAYLOAD)
        peer = pool.submit(serve)
        records.append(capture([exe, 'unix:' + str(path), 'r3', 'r50', 'r1']))
        peer.result()
        assert b'read 3 6c6f63' in records[-1][1]
        def receive():
            conn, _ = server.accept()
            with conn:
                return b''.join(iter(lambda: conn.recv(4096), b''))
        peer = pool.submit(receive)
        records.append(capture([exe, 'unix:' + str(path), 'write', 'wone', 'w-two']))
        assert peer.result() == b'one-two'
    path.unlink()
    # A zero-length datagram is a message. Closing a stream returns EOF.
    for kind in ('datagram', 'stream'):
        path = work / kind
        args = ['opt:listen=1', 'opt:type=' + kind, 'opt:pkt_size=37']
        proc = subprocess.Popen([exe, 'unix:' + str(path), *args, 'r22', 'r22'],
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        with socket.socket(socket.AF_UNIX, socket.SOCK_DGRAM if kind == 'datagram' else socket.SOCK_STREAM) as client:
            while True:
                try:
                    client.connect(str(path))
                    break
                except (FileNotFoundError, ConnectionRefusedError):
                    if proc.poll() is not None:
                        raise AssertionError((kind, proc.communicate()))
                    time.sleep(.01)
            if kind == 'datagram':
                client.send(b'')
            client.sendall(PAYLOAD)
        stdout, stderr = proc.communicate(timeout=15)
        records.append((proc.returncode, stdout, stderr))
        assert proc.returncode == 0 and not path.exists() and PAYLOAD.hex().encode() in stdout, records[-1]
        if kind == 'datagram':
            assert b'packet 0/37\nread 0 ' in stdout, stdout
    with socket.socket(socket.AF_UNIX, socket.SOCK_DGRAM) as existing:
        path = work / 'occupied'
        existing.bind(str(path))
        records.append(capture([exe, 'unix:' + str(path), 'opt:listen=1', 'opt:type=datagram']))
        assert b'open -' in records[-1][1] and path.exists()
    path.unlink()
    records.append(capture([exe, 'unix:' + str(work / 'missing'), 'r1']))
    return records


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('build', type=Path)
    parser.add_argument('--cc', default=os.environ.get('CC', 'clang'))
    args = parser.parse_args()
    build = args.build.resolve()
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        support = [b'gophers' in capture([build / mode / 'ffmpeg', '-hide_banner', '-protocols'])[1].split()
                   for mode in ('stock', 'vive')]
        assert support[0] == support[1], support
        tls = certificates(work) if support[0] else None
        results = []
        for mode in ('stock', 'vive'):
            exe = observer(build / mode, work / mode, build / 'link', args.cc)
            def read(uri, valid):
                return capture([exe, uri, *(['r3', 'r40'] if valid else [])])
            def copy(uri, valid):
                return capture([build / mode / 'ffmpeg', '-v', 'error', '-f', 'data', '-i', uri,
                                '-map', '0', '-c', 'copy', '-f', 'data', 'pipe:1'])
            records = unix(exe, work) + gopher(read) + gopher(copy, cli=True)
            if tls:
                records += gopher(read, tls) + gopher(copy, tls, cli=True)
            results.append(records)
        for i, (stock, vive) in enumerate(zip(*results)):
            assert stock == vive, (i, stock, vive)
        tls_result = 'TLS Gopher exercised' if tls else 'TLS Gopher disabled in both builds'
        print(f'{len(results[0])} local socket histories and command streams matched; {tls_result}.')


if __name__ == '__main__':
    main()
