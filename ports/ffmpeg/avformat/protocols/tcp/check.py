"""Compare both TCP endpoints, including socket customization and accepted child ownership."""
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
from avformat.protocols.check import capture, observer

PAYLOAD = b'protocol\x00stream'


def client(exe, *, nonblock=False):
    with socket.create_server(('127.0.0.1', 0)) as listener, ThreadPoolExecutor(1) as pool:
        listener.settimeout(15)
        def peer():
            conn, _ = listener.accept()
            with conn:
                conn.settimeout(15)
                if not nonblock:
                    conn.sendall(PAYLOAD)
                    conn.shutdown(socket.SHUT_WR)
                return b''.join(iter(lambda: conn.recv(1024), b''))
        wire = pool.submit(peer)
        uri = f'tcp://127.0.0.1:{listener.getsockname()[1]}?tcp_nodelay=1&tcp_keepalive=1&local_addr=127.0.0.1&local_port=0'
        start = [exe, uri, 'opt:recv_buffer_size=4096', 'opt:send_buffer_size=4096', 'opt:tcp_mss=1200', 'both']
        ops = ['nonblock', 'r1'] if nonblock else ['window', 'r3', 'r25', 'r1']
        result = capture([*start, *ops, 'wclient', 'shutdown-write'])
        assert wire.result() == b'client' and result[0] == 0 and b'shutdown 0\n' in result[1], result
        if nonblock:
            assert f'read {-errno.EAGAIN} '.encode() in result[1], result
        else:
            assert b'window 1\nread 3 70726f' in result[1], result
        return result


def listen(exe, mode):
    with socket.socket() as reserved:
        reserved.bind(('127.0.0.1', 0))
        port = reserved.getsockname()[1]
    uri = f'tcp://127.0.0.1:{port}?listen={mode}&listen_timeout=15000'
    proc = subprocess.Popen([exe, uri, 'both', *(['accept'] if mode == 2 else []),
                             'window', 'r3', 'r25', 'r1', 'wreply', 'shutdown-write'],
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    while proc.poll() is None:
        try:
            conn = socket.create_connection(('127.0.0.1', port))
            break
        except ConnectionRefusedError:
            time.sleep(.01)
    else:
        raise AssertionError((mode, proc.communicate()))
    with conn:
        conn.settimeout(15)
        conn.sendall(PAYLOAD)
        conn.shutdown(socket.SHUT_WR)
        reply = b''.join(iter(lambda: conn.recv(1024), b''))
    stdout, stderr = proc.communicate(timeout=15)
    assert reply == b'reply' and proc.returncode == 0 and b'window 1\nread 3 70726f' in stdout, (reply, stdout, stderr)
    return proc.returncode, stdout, stderr


def histories(exe):
    cases = [client(exe), client(exe, nonblock=True), listen(exe, 1), listen(exe, 2)]
    with socket.create_server(('127.0.0.1', 0)) as listener, ThreadPoolExecutor(1) as pool:
        def wait_for_timeout():
            peer, _ = listener.accept()
            with peer:
                peer.settimeout(15)
                return peer.recv(16)
        seen = pool.submit(wait_for_timeout)
        uri = f'tcp://127.0.0.1:{listener.getsockname()[1]}?timeout=20000'
        result = capture([exe, uri, 'both', 'r1', 'wdone'])
        assert seen.result() == b'done' and f'read {-errno.ETIMEDOUT} '.encode() in result[1], result
        cases.append(result)
    for uri in ('tcp://127.0.0.1', 'tcp://127.0.0.1:0', 'tcp://127.0.0.1:65536', 'tcp://[aa::bb::]:1'):
        result = capture([exe, uri])
        assert result[0] == 0 and b'open -' in result[1], result
        cases.append(result)
    with socket.socket() as refused:
        refused.bind(('127.0.0.1', 0))
        cases.append(capture([exe, f'tcp://127.0.0.1:{refused.getsockname()[1]}']))
        assert b'open -' in cases[-1][1], cases[-1]
    return cases


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('build', type=Path)
    parser.add_argument('--cc', default=os.environ.get('CC', 'clang'))
    args = parser.parse_args()
    build = args.build.resolve()
    with tempfile.TemporaryDirectory() as temp:
        results = [histories(observer(build / mode, Path(temp) / mode, build / 'link', args.cc))
                   for mode in ('stock', 'vive')]
        for ix, (stock, vive) in enumerate(zip(*results)):
            assert stock == vive, (ix, stock, vive)
        print(f'{len(results[0])} TCP histories matched, including multi-client accept, half-close and nonblocking IO.')


if __name__ == '__main__':
    main()
