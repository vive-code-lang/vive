"""Publish and play PCM against an independent RTMP peer with signed challenges."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import hmac
from pathlib import Path
import socket
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[3]))
from avformat.protocols.rtmp.live import sample
from avformat.protocols.rtmp.packets.check import encode, obj, text

PLAYER = b'Genuine Adobe Flash Player 001'
SERVER = b'Genuine Adobe Flash Media Server 001'
KEY_SUFFIX = bytes.fromhex('f0eec24a8068bee82e00d0d1029e7e576eec5d2d29806fab93b8e636cfeb31ae')


def exact(sock, n):
    data = bytearray()
    while len(data) < n:
        part = sock.recv(n - len(data))
        if not part:
            raise EOFError
        data.extend(part)
    return bytes(data)


def mac(key, data):
    return hmac.new(key, data, hashlib.sha256).digest()


def imprint_pos(block, off):
    return sum(block[off:off + 4]) % 728 + off + 4


def handshake(sock, variant, publishing):
    request = exact(sock, 1537)
    assert request[0] == 3
    c1 = request[1:]
    ci = imprint_pos(c1, 8)
    first = c1[ci:ci + 32]
    assert first == mac(PLAYER, c1[:ci] + c1[ci + 32:])
    s1 = bytearray((i * 73 + i // 16) & 255 for i in range(1536))
    s1[:8] = bytes.fromhex('1234567800000000')
    if variant == 'plain':
        s2 = c1
    else:
        s1[4:8] = bytes([3, 5, 4, 1])
        place = 772 if variant in ['signed-high', 'bad-response'] else 8
        si = imprint_pos(s1, place)
        s1[si:si + 32] = mac(SERVER, s1[:si] + s1[si + 32:])
        seed = bytes((i * 51 + 7) & 255 for i in range(1504))
        s2 = seed + mac(mac(SERVER + KEY_SUFFIX, first), seed)
        if variant == 'bad-response':
            s2 = s2[:-1] + bytes([s2[-1] ^ 1])
        if variant == 'bad-imprint':
            s1[si] ^= 1
    sock.sendall(b'\x03' + s1 + s2)
    if variant.startswith('bad'):
        try:
            extra = sock.recv(1)
        except ConnectionResetError:
            extra = b''
        assert not extra, 'client advanced beyond invalid challenge'
        return False
    c2 = exact(sock, 1536)
    if publishing or variant == 'plain':
        assert c2 == s1
    else:
        assert c2[-32:] == mac(mac(PLAYER + KEY_SUFFIX, s1[si:si + 32]), c2[:-32])
    return True


class Messages:
    def __init__(self, sock):
        self.sock = sock
        self.chunk = 128
        self.streams = {}

    def get(self):
        while True:
            head, = exact(self.sock, 1)
            mode, channel = head >> 6, head & 63
            if channel < 2:
                channel = 64 + int.from_bytes(exact(self.sock, channel + 1), 'little')
            prior = self.streams.get(channel, (0, 0, 0, 0, 0, 0, bytearray()))
            old_stamp, old_delta, field, size, kind, stream, data = prior
            pending = 0 < len(data) < size
            if mode != 3:
                field = int.from_bytes(exact(self.sock, 3), 'big')
            if mode < 2:
                size = int.from_bytes(exact(self.sock, 3), 'big')
                kind, = exact(self.sock, 1)
            if mode == 0:
                stream = int.from_bytes(exact(self.sock, 4), 'little')
            number = int.from_bytes(exact(self.sock, 4), 'big') if field == 0xffffff else field
            if pending:
                stamp, delta = old_stamp, old_delta
            else:
                delta = old_delta if mode == 3 else number
                stamp = number if mode == 0 else (old_stamp + delta) & 0xffffffff
                data = bytearray()
            data.extend(exact(self.sock, min(self.chunk, size - len(data))))
            self.streams[channel] = stamp, delta, field, size, kind, stream, data
            if len(data) == size:
                if kind == 1:
                    self.chunk = int.from_bytes(data[:4], 'big')
                return kind, stamp, bytes(data)


def number(x):
    return b'\0' + struct.pack('!d', x)


def rpc(name, txn, *values):
    return text(name.encode()) + number(txn) + b'\x05' + b''.join(values)


def status(code):
    return rpc('onStatus', 0, obj([(b'level', text(b'status')), (b'code', text(code.encode()))]))


def rpc_prefix(raw):
    assert raw[:1] == b'\x02'
    n = int.from_bytes(raw[1:3], 'big')
    after = n + 3
    assert raw[after] == 0
    return raw[3:after].decode(), struct.unpack_from('!d', raw, after + 1)[0]


def audio():
    data, pos = sample(), 13
    packets = []
    while pos < len(data):
        size = int.from_bytes(data[pos + 1:pos + 4], 'big')
        time = int.from_bytes(data[pos + 4:pos + 7], 'big')
        packets.append((time, data[pos + 11:pos + 11 + size]))
        pos += 15 + size
    return packets


def serve(listener, variant, publish):
    with listener.accept()[0] as sock:
        sock.settimeout(6)
        if not handshake(sock, variant, publish):
            return (), []
        reader = Messages(sock)
        chunk = 128
        def send(kind, data, *, channel=3, stream=0, stamp=0):
            wire = encode([(channel, kind, stamp, stream, data)], chunk)
            sock.sendall(wire)
        history, media = [], []
        ping = bytes.fromhex('000601020304')
        while True:
            try:
                kind, timestamp, data = reader.get()
            except (EOFError, ConnectionResetError):
                break
            if kind == 4:
                if data[:2] == b'\0\x07':
                    assert data[2:] == ping[2:]
                    history.append('pong')
                continue
            if kind == 8:
                media.append((timestamp, data))
                continue
            if kind != 20:
                continue
            name, txn = rpc_prefix(data)
            history.append(name)
            if name == 'connect':
                send(1, (256).to_bytes(4, 'big'), channel=2)
                chunk = 256
                send(5, (2000000).to_bytes(4, 'big'), channel=2)
                send(6, (2000000).to_bytes(4, 'big') + b'\x02', channel=2)
                send(4, ping, channel=2)
                send(20, rpc('_result', txn, obj([(b'code', text(b'NetConnection.Connect.Success'))])))
            elif name == 'createStream':
                send(20, rpc('_result', txn, number(1)))
            elif name == 'publish':
                send(20, status('NetStream.Publish.Start'), stream=1)
            elif name == 'getStreamLength':
                send(20, rpc('_result', txn, number(0.15)))
            elif name == 'play':
                send(20, status('NetStream.Play.Start'), stream=1)
                for stamp, payload in audio():
                    send(8, payload, channel=4, stream=1, stamp=stamp)
                send(20, status('NetStream.Play.Stop'), stream=1)
                break
        if not publish:
            sock.shutdown(socket.SHUT_WR)
            try:
                while sock.recv(4096):
                    pass
            except (TimeoutError, ConnectionResetError):
                pass
        assert 'connect' in history and 'createStream' in history and 'pong' in history, history
        assert ('publish' if publish else 'play') in history, history
        if publish:
            assert 'releaseStream' in history and 'FCPublish' in history, history
        return tuple(history), media


def trial(exe, variant, publish, source):
    with socket.create_server(('127.0.0.1', 0)) as listener, ThreadPoolExecutor(1) as threads:
        listener.settimeout(7)
        serving = threads.submit(serve, listener, variant, publish)
        url = f'rtmp://127.0.0.1:{listener.getsockname()[1]}/live/audio'
        args = ['-f', 'flv', '-i', source, '-map', '0:a', '-c', 'copy', '-f', 'flv', url] if publish else [
            '-analyzeduration', '1', '-probesize', '32', '-f', 'flv', '-i', url, '-map', '0:a', '-frames:a', '15', '-c', 'copy', '-f', 'data', 'pipe:1']
        try:
            run = subprocess.run([exe, '-nostdin', '-v', 'error', *args], capture_output=True, timeout=12)
        except subprocess.TimeoutExpired:
            serving.result()
            raise
        seq, media = serving.result()
        if variant.startswith('bad'):
            assert run.returncode != 0 and not seq, run.stderr
            return 'bad'
        assert run.returncode == 0, (variant, run.stderr, seq)
        if publish:
            assert media == audio(), (len(media), seq)
        else:
            assert run.stdout == b''.join(data[1:] for _, data in audio()), (len(run.stdout), seq)
        return seq


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('build', type=Path)
    args = parser.parse_args()
    evidence = []
    with tempfile.TemporaryDirectory() as tmp:
        source = Path(tmp) / 'sample.flv'
        source.write_bytes(sample())
        for mode in ['stock', 'vive']:
            exe = (args.build / mode / 'ffmpeg').resolve()
            cases = [trial(exe, variant, False, source) for variant in
                     ('plain', 'signed-low', 'signed-high', 'bad-response', 'bad-imprint')]
            cases.append(trial(exe, 'plain', True, source))
            evidence.append(cases)
            print(f'{mode}: both signed challenge placements, unsigned publish/play, invalid challenges '
                  'and 13,230 PCM bytes through an independent RTMP peer passed.', flush=True)
    assert evidence[0] == evidence[1], evidence


if __name__ == '__main__':
    main()
