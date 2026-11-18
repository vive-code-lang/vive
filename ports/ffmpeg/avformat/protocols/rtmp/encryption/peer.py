"""Play and publish encrypted RTMP media against an independent DH/RC4 peer."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from select import select
import socket
import subprocess
import sys
import tempfile
from threading import Thread

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[3]))
from avformat.protocols.rtmp.encryption.check import P, RC4, digest
from avformat.protocols.rtmp.live import sample
from avformat.protocols.rtmp.packets.peer import (
    PLAYER, SERVER, KEY_SUFFIX, audio, conversation, exact, imprint_pos, media_args,
)


class CipherStream:
    def __init__(self, sock, secret, client, server):
        self.sock = sock
        self.decrypt = RC4(digest(secret, server)[:16])
        self.encrypt = RC4(digest(secret, client)[:16])
        for cipher in (self.decrypt, self.encrypt):
            cipher.apply(bytes(1536))

    def recv(self, size):
        return self.decrypt.apply(self.sock.recv(size))

    def sendall(self, data):
        self.sock.sendall(self.encrypt.apply(data))

    def shutdown(self, how):
        self.sock.shutdown(how)


def peer(sock, publish, low_digest, change_chunk):
    with sock:
        sock.settimeout(10)
        assert exact(sock, 1) == b'\x06'
        c1 = exact(sock, 1536)
        ci = imprint_pos(c1, 772)
        challenge = c1[ci:ci + 32]
        assert challenge == digest(PLAYER, c1[:ci] + c1[ci + 32:])
        pos = 8 + sum(c1[768:772]) % 632
        client = c1[pos:pos + 128]
        # Use a full-width shared secret for legacy unpadded native DH implementations.
        exponent = 41
        while (shared := pow(int.from_bytes(client, 'big'), exponent, P)).bit_length() <= 1016:
            exponent += 1
        secret = shared.to_bytes(128, 'big')
        public = pow(2, exponent, P).to_bytes(128, 'big')
        s1 = bytearray((i * 73 + i // 16) & 255 for i in range(1536))
        s1[:8] = bytes.fromhex('1234567803050401')
        keypos = (772 + sum(s1[1532:1536]) % 632) if low_digest else (8 + sum(s1[768:772]) % 632)
        s1[keypos:keypos + 128] = public
        si = imprint_pos(s1, 8 if low_digest else 772)
        s1[si:si + 32] = digest(SERVER, s1[:si] + s1[si + 32:])
        seed = bytes((i * 51 + 7) & 255 for i in range(1504))
        s2 = seed + digest(digest(SERVER + KEY_SUFFIX, challenge), seed)
        sock.sendall(b'\x06' + s1 + s2)
        c2 = exact(sock, 1536)
        if publish:
            assert c2 == s1
        else:
            assert c2[-32:] == digest(digest(PLAYER + KEY_SUFFIX, s1[si:si + 32]), c2[:-32])
        return conversation(CipherStream(sock, secret, client, public), publish, change_chunk=change_chunk)


@contextmanager
def tunnel(transport):
    """Bridge HTTP open/send/idle/close requests to a single opaque byte stream."""
    commands = []

    class Tunnel(BaseHTTPRequestHandler):
        protocol_version = 'HTTP/1.1'

        def log_message(self, *args):
            pass

        def do_POST(self):
            body = self.rfile.read(int(self.headers['Content-Length']))
            parts = self.path.strip('/').split('/')
            command = parts[0]
            if command == 'open':
                assert parts == ['open', '1'] and not commands
                response = b'peer\n'
            else:
                assert parts[1:] == ['peer', str(len(commands) - 1)], parts
                response = bytearray([1])
                if command == 'close':
                    transport.shutdown(socket.SHUT_WR)
                else:
                    if command == 'send':
                        transport.sendall(body)
                    else:
                        assert command == 'idle'
                    while select([transport], [], [], 0.01)[0]:
                        chunk = transport.recv(32768)
                        if not chunk:
                            break
                        response.extend(chunk)
            commands.append(command)
            self.send_response(200)
            self.send_header('Content-Length', str(len(response)))
            self.end_headers()
            self.wfile.write(response)

    with ThreadingHTTPServer(('127.0.0.1', 0), Tunnel) as server:
        thread = Thread(target=server.serve_forever)
        thread.start()
        try:
            yield server.server_port
        finally:
            server.shutdown()
            thread.join()
    assert commands[0] == 'open' and commands[-1] == 'close' and 'send' in commands, commands


def test_session(exe, source, tunneled, publish, low_digest, checked):
    # Stock reads its chunk-size acknowledgement after encrypting it in place.
    change_chunk = checked or not publish

    def run(port):
        scheme = 'rtmpte' if tunneled else 'rtmpe'
        url = f'{scheme}://127.0.0.1:{port}/live/audio'
        args = media_args(url, publish, source)
        if tunneled and publish and not checked:
            # The stock tunnel discards buffered media on close. Flush its reference stream packet by packet.
            args[-1:-1] = ['-rtmp_flush_interval', '1']
        return subprocess.run([exe, '-nostdin', '-v', 'error', *args], capture_output=True, timeout=24)

    with ThreadPoolExecutor(1) as pool:
        if tunneled:
            stream, transport = socket.socketpair()
            serving = pool.submit(peer, stream, publish, low_digest, change_chunk)
            with transport, tunnel(transport) as port:
                result = run(port)
        else:
            with socket.create_server(('127.0.0.1', 0)) as listener:
                listener.settimeout(10)
                serving = pool.submit(lambda: peer(listener.accept()[0], publish, low_digest, change_chunk))
                result = run(listener.getsockname()[1])
        assert result.returncode == 0, (exe, tunneled, publish, result.stderr[-1000:])
        history, media = serving.result()
    if publish:
        assert media == audio(), (len(media), history)
    else:
        assert result.stdout == b''.join(payload[1:] for _, payload in audio()), (len(result.stdout), history)
    return history


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('build', type=Path)
    args = parser.parse_args()
    histories = []
    with tempfile.TemporaryDirectory() as tmp:
        source = Path(tmp) / 'input.flv'
        source.write_bytes(sample())
        for mode in ('stock', 'vive'):
            exe = (args.build / mode / 'ffmpeg').resolve()
            cases = {}
            for tunneled in (False, True):
                for publish, low in ((False, False), (False, True), (True, True)):
                    case = tunneled, publish, low
                    cases[case] = test_session(exe, source, *case, mode == 'vive')
                    print(mode, 'RTMPTE' if tunneled else 'RTMPE', 'publish' if publish else 'play',
                          'low' if low else 'high', '13230 PCM bytes', flush=True)
            histories.append(cases)
    for case, reference in histories[0].items():
        tunneled, publish, _ = case
        # The checked tunnel also delivers the two queued teardown commands.
        if tunneled and publish:
            reference += ('FCUnpublish', 'deleteStream')
        assert histories[1][case] == reference, (case, histories[1][case], reference)


if __name__ == '__main__':
    main()
