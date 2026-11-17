"""Exercise registered UDP and UDPLite callbacks with real local datagram peers."""
import argparse
from contextlib import contextmanager
import errno
import json
import os
from pathlib import Path
import select
import shlex
import socket
import subprocess
import tempfile
import time

HERE = Path(__file__).resolve().parent


def observer(target, output, link, cc):
    settings = dict(line.split('=', 1) for line in (target / 'ffbuild/config.mak').read_text().splitlines() if '=' in line)
    libs = ['avformat', 'avcodec', 'avutil']
    flags = [word for lib in libs for word in shlex.split(settings['EXTRALIBS-' + lib])]
    subprocess.run([cc, '-I', target, '-I', target / settings['SRC_PATH'], HERE / 'observe.c',
                    *(target / f'lib{lib}/lib{lib}.a' for lib in libs), '-L' + str(link), *flags, '-o', output], check=True)
    return output


class Session:
    def __init__(self, process):
        self.process = process
        self.open = self.event().split()
        assert self.open[0] == 'open', self.open

    def event(self):
        ready, _, _ = select.select([self.process.stdout], [], [], 15)
        if not ready:
            raise TimeoutError(f'UDP observer stopped responding: {self.process.args}')
        result = self.process.stdout.readline().rstrip('\n')
        if not result:
            raise RuntimeError((self.process.poll(), self.process.stderr.read()))
        return result

    def command(self, cmd):
        self.process.stdin.write(cmd + '\n')
        self.process.stdin.flush()
        return self.event()

    @property
    def port(self):
        assert self.open[1] == '0', self.open
        return int(self.open[2])

    def packet(self, count, payload, where):
        response = self.command('r' + str(count)).split()
        expected = payload[:count]
        assert response[:4] == ['read', str(len(expected)), where[0], str(where[1])], (response, expected, where)
        assert response[4:] == ([expected.hex()] if expected else []), response
        return (len(expected), expected.hex())


@contextmanager
def session(exe, mode, uri, *options):
    process = subprocess.Popen([exe, mode, uri, *options], text=True, bufsize=1,
                               stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    try:
        client = Session(process)
        yield client
        if client.open[1] == '0':
            assert client.command('q') == 'close 0'
        assert process.wait(timeout=15) == 0
    finally:
        if process.poll() is None:
            process.kill()
            process.wait()
        for stream in (process.stdin, process.stdout, process.stderr):
            stream.close()


def peer(family=socket.AF_INET, proto=0):
    s = socket.socket(family, socket.SOCK_DGRAM, proto)
    s.bind(('::1' if family == socket.AF_INET6 else '127.0.0.1', 0))
    s.settimeout(5)
    return s


def unicast(exe, scheme, proto, family, queued):
    host, url_host = ('::1', '[::1]') if family == socket.AF_INET6 else ('127.0.0.1', '127.0.0.1')
    fifo = 4 if queued else 0
    results = []
    with peer(family, proto) as src, session(exe, 'r', f'{scheme}://{url_host}:0?fifo_size={fifo}') as rx:
        sender = src.getsockname()[:2]
        assert rx.open[3:] == ['65536', '1', '1'], rx.open
        for count, payload in [(2, b'abcdef'), (24, b'next'), (24, b''), (24, b'last\x00')]:
            src.sendto(payload, (host, rx.port))
            results.append(rx.packet(count, payload, sender))
        results.append(rx.command('s'))
    with peer(family, proto) as dst:
        target = dst.getsockname()[:2]
        rate = '&bitrate=8000000&burst_bits=256' if queued else ''
        with session(exe, 'w', f'{scheme}://{url_host}:{target[1]}?fifo_size={fifo}&pkt_size=99{rate}') as tx:
            assert tx.open[3:] == ['99', '1', '1'], tx.open
            for text in ('abc', '', 'last-packet'):
                assert tx.command('w' + text) == f'write {len(text)}'
        # Closing a paced writer drains all pending datagrams before joining.
        expected = [b'abc', b'last-packet'] if queued else [b'abc', b'', b'last-packet']
        packets = [dst.recv(100) for _ in expected]
        assert packets == expected, packets
        results.append([p.hex() for p in packets])
    return results


def endpoints(exe):
    with peer() as first, peer() as second, session(exe, 'w', f'udp://127.0.0.1:{first.getsockname()[1]}?fifo_size=0') as tx:
        assert tx.command('wone') == 'write 3' and first.recv(8) == b'one'
        assert tx.command(f'a{second.getsockname()[1]} 1 1') == f'address {-errno.EIO}'
        assert tx.command(f'a{second.getsockname()[1]} 1 0') == 'address 0'
        assert tx.command('wtwo') == 'write 3' and second.recv(8) == b'two'
        assert tx.command(f'uudp://127.0.0.1:{first.getsockname()[1]}?connect=0') == 'url 0'
        # Disabling FFmpeg's connected mode does not disconnect the OS socket.
        # Linux permits sendto to a new peer; Darwin returns EISCONN.
        with peer() as oracle:
            oracle.connect(second.getsockname())
            try:
                expected = oracle.sendto(b'probe', first.getsockname())
                assert first.recv(8) == b'probe'
            except OSError as exc:
                expected = -exc.errno
        code = tx.command('wthree')
        assert code == f'write {expected}', code
        if expected >= 0:
            assert first.recv(8) == b'three'
        assert tx.command(f'uudp://127.0.0.1:{first.getsockname()[1]}?connect=1') == 'url 0'
        assert tx.command('wfour') == 'write 4' and first.recv(8) == b'four'
        return code


def errors(exe, threads):
    result = []
    for mode, uri, options in [
        ('w', 'udp://:0', ()), ('r', 'udp://127.0.0.1:0?pkt_size=invalid', ()),
        ('r', 'udp://127.0.0.1:0?dscp=64', ()), ('r', 'udp://127.0.0.1:0', ('ttl=300',)),
        ('r', 'udp://127.0.0.1:0?sources=127.0.0.1&block=127.0.0.1', ()),
        ('r', 'udp://127.0.0.1:0?sources=::bad::', ()),
    ]:
        with session(exe, mode, uri, *options) as client:
            assert int(client.open[1]) < 0, (uri, client.open)
            result.append(int(client.open[1]))
    with peer() as src:
        for fifo in ([0, 8] if threads else [0]):
            with session(exe, 'r', f'udp://127.0.0.1:0?fifo_size={fifo}&sources=127.0.0.1') as rx:
                src.sendto(b'ok', ('127.0.0.1', rx.port))
                rx.packet(9, b'ok', src.getsockname())
            with session(exe, 'r', f'udp://127.0.0.1:0?fifo_size={fifo}&block=127.0.0.1') as rx:
                src.sendto(b'blocked', ('127.0.0.1', rx.port))
                assert rx.command('r9') == f'read {-errno.EAGAIN if fifo else -errno.EINTR}'
        if threads:
            with session(exe, 'r', 'udp://127.0.0.1:0?fifo_size=1') as rx:
                src.sendto(b'x' * 500, ('127.0.0.1', rx.port))
                assert rx.command('r22') == f'read {-errno.EIO}'
            with session(exe, 'r', 'udp://127.0.0.1:0?fifo_size=1&overrun_nonfatal=1') as rx:
                src.sendto(b'x' * 500, ('127.0.0.1', rx.port))
                src.sendto(b'live', ('127.0.0.1', rx.port))
                rx.packet(22, b'live', src.getsockname())
            with session(exe, 'w', f'udp://127.0.0.1:{src.getsockname()[1]}?bitrate=1000000&fifo_size=1') as tx:
                assert tx.command('w' + 'x' * 200) == f'write {-errno.ENOMEM}'
    with session(exe, 'rn', 'udp://127.0.0.1:0?fifo_size=0') as rx:
        assert rx.command('r8') == f'read {-errno.EAGAIN}'
    return result


def multicast(exe, source_filter):
    group = '239.255.13.29'
    with peer() as reserve:
        port = reserve.getsockname()[1]
    options = '?fifo_size=0&localaddr=127.0.0.1&reuse=1'
    if source_filter:
        options += '&sources=127.0.0.1'
    with session(exe, 'r', f'udp://{group}:{port}' + options) as rx:
        if rx.open[1] != '0':
            return {'open': int(rx.open[1])}
        with peer() as src:
            src.setsockopt(socket.IPPROTO_IP, socket.IP_MULTICAST_IF, socket.inet_aton('127.0.0.1'))
            src.sendto(b'group', (group, port))
            return {'read': rx.packet(12, b'group', src.getsockname())}


def ffmpeg_output(binary, work):
    data = bytes(range(188)); source = work / 'packet.bin'; source.write_bytes(data)
    with peer() as dst:
        uri = f'udp://127.0.0.1:{dst.getsockname()[1]}?fifo_size=0'
        p = subprocess.run([binary, '-v', 'error', '-f', 'data', '-i', source, '-map', '0', '-c', 'copy',
                            '-f', 'data', uri], capture_output=True, timeout=15)
        assert (p.returncode, p.stdout, p.stderr) == (0, b'', b''), p
        assert dst.recv(65536) == data


def qualify(build, work, mode, cc):
    target = build / mode
    exe = observer(target, work / (mode + '-observe'), build / 'link', cc)
    threads = '#define HAVE_PTHREAD_CANCEL 1' in (target / 'config.h').read_text().splitlines()
    outcomes = {'threads': threads}
    for family, version in [(socket.AF_INET, 4), (socket.AF_INET6, 6)]:
        for queue in ([False, True] if threads else [False]):
            outcomes[f'udp{version}/' + ('fifo' if queue else 'direct')] = unicast(exe, 'udp', 0, family, queue)
    lite = getattr(socket, 'IPPROTO_UDPLITE', 136)
    try:
        with peer(proto=lite):
            pass
    except OSError as e:
        with session(exe, 'r', 'udplite://127.0.0.1:0?fifo_size=0') as rx:
            assert int(rx.open[1]) < 0, rx.open
            outcomes['udplite'] = {'kernel_errno': e.errno, 'open': int(rx.open[1])}
    else:
        outcomes['udplite'] = unicast(exe, 'udplite', lite, socket.AF_INET, False)
    outcomes['retarget_after_connect'] = endpoints(exe)
    outcomes['errors'] = errors(exe, threads)
    outcomes['multicast'] = multicast(exe, False)
    outcomes['source_multicast'] = multicast(exe, True)
    ffmpeg_output(target / 'ffmpeg', work)
    return outcomes


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('build', type=Path)
    parser.add_argument('--cc', default=os.environ.get('CC', 'clang'))
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        results = [qualify(args.build.resolve(), Path(directory), mode, args.cc) for mode in ('stock', 'vive')]
        assert results[0] == results[1], results
        print(json.dumps(results[0], indent=2))
        print('Stock and Surface UDP callback histories and ffmpeg packet output matched.')


if __name__ == '__main__':
    main()
