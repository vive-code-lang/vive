"""Cross-connect stock and checked OpenSSL TLS, DTLS and external UDP endpoints."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import errno
import os
from pathlib import Path
import socket
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2]))
from avformat.protocols.check import capture, observer, verify_callbacks
from avformat.protocols.tls_openssl.build import ROOTS
from avformat.protocols.tls_openssl.material_check import validate_material


def paired(server, client, scheme, server_opts=(), client_opts=(), *, success=True):
    transport = socket.SOCK_STREAM if scheme == 'tls' else socket.SOCK_DGRAM
    with socket.socket(socket.AF_INET, transport) as pick:
        pick.bind(('127.0.0.1', 0))
        port = pick.getsockname()[1]
    env = dict(os.environ, http_proxy='', no_proxy='')
    with ThreadPoolExecutor(1) as pool:
        response = pool.submit(capture, [server, 'server', scheme, str(port), *server_opts], env=env, timeout=15)
        deadline = time.monotonic() + 10
        while time.monotonic() < deadline and not response.done():
            with socket.socket(socket.AF_INET, transport) as probe:
                try: probe.bind(('127.0.0.1', port))
                except OSError as exc:
                    if exc.errno == errno.EADDRINUSE: break
                    raise
            time.sleep(.01)
        else: raise AssertionError(('listener unavailable', scheme, response.done()))
        request = capture([client, 'client', scheme, str(port), *client_opts], env=env, timeout=15)
        outgoing = response.result()
    if not success:
        for result in (request, outgoing):
            assert result[0] == 0 and b'status -' in result[1], result
        return request, outgoing
    for result in (request, outgoing):
        assert result[0] == 0 and b'status 1 ' in result[1] and b'matched 1' in result[1], (scheme,result)
        assert f'retained {int(scheme == "external")}'.encode() in result[1], result
    counted = int(request[1].split(b'data ')[1].split()[0])
    assert (counted == 3200 if scheme == 'tls' else 0 < counted < 1200), (scheme, counted)
    assert b'empty -' in request[1], request
    return request, outgoing


def refusal(exe, options):
    with socket.create_server(('127.0.0.1', 0)) as listener, ThreadPoolExecutor(1) as pool:
        listener.settimeout(8)
        def peer():
            sock, _ = listener.accept()
            with sock:
                sock.settimeout(8)
                try:
                    sock.recv(4096)
                    sock.sendall(b'plain peer')
                except OSError:
                    pass
        done = pool.submit(peer)
        result = capture([exe, 'client', 'tls', str(listener.getsockname()[1]), *options], timeout=12,
                         env=dict(os.environ, http_proxy='', no_proxy=''))
        done.result()
        assert result[0] == 0 and b'status -' in result[1], (options,result)
        return result


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('build', type=Path)
    p.add_argument('--cc', default=os.environ.get('CC', 'clang'))
    args = p.parse_args()
    root = args.build.resolve()
    verify_callbacks(root, {'tls_openssl': ROOTS})
    with tempfile.TemporaryDirectory() as temp:
        d = Path(temp)
        cert, key = d/'cert.pem', d/'key.pem'
        subprocess.run(['openssl', 'req', '-x509', '-newkey', 'rsa:2048', '-nodes', '-days', '1', '-subj', '/CN=localhost',
                        '-out', cert, '-keyout', key], check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        peers = {mode: observer(root/mode, d/mode, root/'link', args.cc, HERE/'peer.c') for mode in ('stock','vive')}
        materials = validate_material(root, args.cc, d)
        comparisons = 0
        for scheme in ('tls','dtls','external'):
            for options in ((), ('cert_file='+str(cert), 'key_file='+str(key))):
                reference = paired(peers['stock'], peers['stock'], scheme, options)
                for left, right in [('vive','vive'), ('stock','vive'), ('vive','stock')]:
                    assert paired(peers[left], peers[right], scheme, options) == reference, (scheme,left,right)
                    comparisons += 1
        for options in ((), ('cert_file='+str(d/'missing'),), ('key_file='+str(d/'missing'),),
                        ('cert_pem=invalid',), ('key_pem=invalid',)):
            assert refusal(peers['stock'], options) == refusal(peers['vive'], options), options
        print(f'{comparisons} mixed and checked TLS/DTLS endpoint pairs matched stock with blocked reads, MTU clipping, SRTP exporters and externally owned sockets; {materials} public PEM reader cases and five failed opens matched; both freshly generated certificates and private keys verified.')


if __name__ == '__main__':
    main()
