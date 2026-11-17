"""Compare registered RTP/SRTP protocols and RFC 3711 packet protection with stock FFmpeg."""
import argparse
import base64
from contextlib import ExitStack, contextmanager
import errno
import functools
import hashlib
import hmac
from pathlib import Path
import select
import socket
import struct
import operator
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2]))
from upstream.avclient import client_link

KEY = base64.b64encode(bytes.fromhex('e1f97a0d3e018be0d64fa32c06de41390ec675ad498afeebb6960b3aabe6')).decode()
SUITE = 'AES_CM_128_HMAC_SHA1_80'
RFC_KEYS = ['c61e7a93744f39ee10734afe3ff7a087', 'cebe321f6ff7716b6fd4ab49af256a156d38baa4',
            '30cbbc08863d8c85d49db34a9ae1']
INVALID = -1094995529


def build_client(target, src, out):
    cmd = client_link(target)
    cmd[cmd.index('-o') + 1] = out
    cmd[1:1] = ['-I.', '-Isrc', str(src)]
    subprocess.run(cmd, cwd=target, check=True)
    return out


def line(proc):
    if not select.select([proc.stdout], [], [], 10)[0]:
        raise TimeoutError(proc.args)
    result = proc.stdout.readline()
    if not result:
        raise RuntimeError((proc.poll(), proc.stderr.read()))
    return result.strip().split()


def request(proc, message):
    proc.stdin.write(message + '\n')
    proc.stdin.flush()
    return line(proc)


@contextmanager
def session(exe, *args):
    p = subprocess.Popen([exe, *args], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                         text=True, bufsize=1)
    try:
        yield p
        p.stdin.close()
        p.wait(10)
        if p.returncode:
            raise RuntimeError((p.returncode, p.stderr.read()))
    finally:
        if p.poll() is None:
            p.kill()
        p.wait()


def media(seq=321, payload=None, flags=0x80, kind=96):
    if payload is None:
        payload = bytes(range(97))
    return struct.pack('!BBHII', flags, kind, seq, 0x10203040, 0xa1234567) + payload


def control(kind=200, payload=b'report payload'):
    return struct.pack('!BBHI', 0x80, kind, 5, 0x10203040) + payload


def key(proc, suite=SUITE):
    return request(proc, 'k' + suite + ' ' + KEY)


def seal(proc, pkt, capacity=10000):
    return request(proc, 's' + str(capacity) + ' ' + pkt.hex())


def recover(proc, pkt):
    return request(proc, 'd' + pkt.hex())


def tag(auth_key, pkt, roc=None, size=10):
    trailer = b'' if roc is None else struct.pack('!I', roc)
    return hmac.new(auth_key, pkt + trailer, hashlib.sha1).digest()[:size]


def packets(exe):
    histories = []
    for suite, rtp_tag, rtcp_tag in [(SUITE, 10, 10), ('SRTP_AES128_CM_HMAC_SHA1_80', 10, 10),
                                      ('AES_CM_128_HMAC_SHA1_32', 4, 4), ('SRTP_AES128_CM_HMAC_SHA1_32', 4, 10)]:
        with session(exe, 'crypto') as enc, session(exe, 'crypto') as dec:
            keys = key(enc, suite)
            assert keys[:5] == ['key', '0', str(rtp_tag), str(rtcp_tag), '1'] and keys[5:8] == RFC_KEYS, keys
            assert key(dec, suite) == keys
            auth, auth_c = bytes.fromhex(keys[6]), bytes.fromhex(keys[9])
            data = [media(s, bytes(range(n))) for s, n in [(65534, 0), (65535, 1), (0, 17), (1, 16), (4, 77)]]
            # The CSRC and the complete extension stay in the clear.
            extra = b'\x01\x02\x03\x04' + b'\xbe\xde\x00\x02' + b'abcdefgh'
            data.append(media(5, extra + b'another payload', flags=0x91))
            for i, pkt in enumerate(data):
                refused = seal(enc, pkt, len(pkt) + rtp_tag - 1)
                assert refused[1:3] == ['0', 'a5' * len(pkt)], refused
                output = seal(enc, pkt, len(pkt) + rtp_tag)
                wire = bytes.fromhex(output[2])
                clear = 12 + (len(extra) if i == len(data) - 1 else 0)
                assert int(output[1]) == len(pkt) + rtp_tag and wire[:clear] == pkt[:clear]
                assert wire[-rtp_tag:] == tag(auth, wire[:-rtp_tag], int(output[-2]), rtp_tag)
                tampered = wire[:-1] + bytes([wire[-1] ^ 1])
                damaged = recover(dec, tampered)
                assert int(damaged[1]) == INVALID and int(damaged[2]) == len(wire)
                decoded = recover(dec, wire)
                assert decoded[1:3] == ['0', str(len(pkt))] and bytes.fromhex(decoded[3])[:len(pkt)] == pkt
                histories.extend([refused, output, damaged, decoded])
            for kind in [192, 195, 200, 205, 210]:
                pkt = control(kind)
                output = seal(enc, pkt)
                wire = bytes.fromhex(output[2])
                assert wire[:8] == pkt[:8] and wire[-rtcp_tag:] == tag(auth_c, wire[:-rtcp_tag], size=rtcp_tag)
                decoded = recover(dec, wire)
                assert decoded[1:3] == ['0', str(len(pkt))] and bytes.fromhex(decoded[3])[:len(pkt)] == pkt
                histories.extend([output, decoded])
            clear = control(payload=b'plaintext SRTCP')
            body = clear + struct.pack('!I', 19)
            decoded = recover(dec, body + tag(auth_c, body, size=rtcp_tag))
            assert decoded[1:3] == ['0', str(len(clear))] and decoded[3].startswith(clear.hex())
            histories.append(decoded)
            # A valid MAC publishes the new length before malformed CSRC or
            # extension fields fail. A corrupt MAC leaves it untouched.
            for bad in [media(6, b'', flags=0x8f), media(7, b'\x00\x01\xff\xff', flags=0x90)]:
                malformed = recover(dec, bad + tag(auth, bad, 1, rtp_tag))
                assert malformed[1:3] == [str(INVALID), str(len(bad))]
                histories.extend([malformed, seal(enc, bad)])
            for n in range(13):
                histories.append(seal(enc, media()[:n]))
            for bad_suite, bad_key in [('unknown', KEY), (suite, 'bad')]:
                failed = request(enc, 'k' + bad_suite + ' ' + bad_key)
                assert failed[1] == str(-errno.EINVAL) and failed[4] == '0'
                histories.append(failed)
            histories.append(key(enc, suite))
    return histories


def peer(stack, family=socket.AF_INET, port=0):
    s = stack.enter_context(socket.socket(family, socket.SOCK_DGRAM))
    s.bind(('127.0.0.1' if family == socket.AF_INET else '::1', port))
    s.settimeout(2)
    return s


def neighbors(stack, offsets=(0, 1)):
    while True:
        trial = ExitStack()
        try:
            first = peer(trial)
            base = first.getsockname()[1]
            if base + offsets[-1] <= 65535:
                sockets = [first] + [peer(trial, port=base + offset) for offset in offsets[1:]]
                stack.enter_context(trial)
                return sockets
        except OSError as err:
            if err.errno != errno.EADDRINUSE:
                raise
        trial.close()


def url(scheme, addr, peer_data, peer_control, suffix=''):
    return (f'{scheme}://{addr}:{peer_data.getsockname()[1]}?localrtpport=0&localrtcpport=0&'
            f'rtcpport={peer_control.getsockname()[1]}{suffix}')


def ready(proc, mask):
    deadline = time.monotonic() + 2
    while int(request(proc, 'p')[1]) & mask != mask:
        if time.monotonic() >= deadline:
            raise TimeoutError((proc.args, mask))


def received(proc, amount, expected):
    deadline = time.monotonic() + 2
    while True:
        record = request(proc, 'r' + str(amount))
        if record != ['read', str(-errno.EAGAIN)] or time.monotonic() >= deadline:
            break
    assert record == ['read', str(len(expected)), *([expected.hex()] if expected else [])], record


def net(exe):
    for family, addr, localhost in [(socket.AF_INET, '127.0.0.1', '127.0.0.1'), (socket.AF_INET6, '[::1]', '::1')]:
        with ExitStack() as stack:
            r, c = peer(stack, family), peer(stack, family)
            connection = url('rtp', addr, r, c, '&pkt_size=1337')
            with session(exe, 'rwn', connection) as p:
                opened = line(p)
                assert opened[:2] == ['open', '0'] and opened[4:] == ['1337', '1', '1'], opened
                media_to, control_to = [(localhost, int(n)) for n in opened[2:4]]
                assert request(p, 'r100') == ['read', str(-errno.EAGAIN)]
                r.sendto(media(), media_to)
                c.sendto(control(), control_to)
                ready(p, 3)
                received(p, 120, control())
                received(p, 15, media()[:15])
                assert request(p, 'w00') == ['write', str(-errno.EINVAL)]
                for kind, sock in [(191, r), (192, c), (195, c), (196, r), (199, r),
                                   (200, c), (210, c), (211, r), (224, r)]:
                    pkt = media(kind=kind)
                    assert request(p, 'w' + pkt.hex()) == ['write', str(len(pkt))]
                    assert sock.recv(1024) == pkt
                new_r, new_c = peer(stack, family), peer(stack, family)
                assert request(p, 'u' + url('rtp', addr, new_r, new_c)) == ['remote', '0']
                for pkt, sock in [(media(), new_r), (control(), new_c)]:
                    assert request(p, 'w' + pkt.hex()) == ['write', str(len(pkt))]
                    assert sock.recv(512) == pkt
                assert request(p, 's')[0] == 'seek'
                assert request(p, 'i') == ['interrupt']
                assert int(request(p, 'r128')[1]) < 0
                assert request(p, 'q') == ['close', '0']
    with ExitStack() as stack:
        r, c = neighbors(stack)
        for control_first in [False, True]:
            with session(exe, 'rwn', url('rtp', '127.0.0.1', r, c, '&write_to_source=1')) as p:
                opened = line(p)
                assert opened[1] == '0', opened
                # RTP deliberately reports success before it learns a destination.
                assert request(p, 'w' + control().hex()) == ['write', str(len(control()))]
                assert not select.select([r, c], [], [], 0)[0]
                source, sample, index = (c, control(), 3) if control_first else (r, media(), 2)
                source.sendto(sample, ('127.0.0.1', int(opened[index])))
                received(p, 200, sample)
                for sock, pkt in [(r, media()), (c, control())]:
                    assert request(p, 'w' + pkt.hex()) == ['write', str(len(pkt))]
                    assert sock.recv(1024) == pkt
                assert request(p, 'q') == ['close', '0']
        for scheme, extra in [('rtp', '&timeout=1'), ('rtp', '&block=127.0.0.1'), ('rtp', '&sources=127.0.0.1')]:
            with session(exe, 'rwn', url(scheme, '127.0.0.1', r, c, extra)) as p:
                opened = line(p)
                assert opened[1] == '0', opened
                if 'timeout' in extra:
                    assert request(p, 'r80') == ['read', str(-errno.ETIMEDOUT)]
                else:
                    r.sendto(media(), ('127.0.0.1', int(opened[2])))
                    if 'block' in extra:
                        ready(p, 1)
                        assert request(p, 'r150') == ['read', str(-errno.EAGAIN)]
                    else:
                        received(p, 150, media())
                assert request(p, 'q') == ['close', '0']
        base = url('rtp', '127.0.0.1', r, c)
        invalid = []
        for extra in ['&rtcpport=invalid', '&pkt_size', '&fec=unknown', '&fec=prompeg==bad']:
            with session(exe, 'wn', base + extra) as p:
                outcome = line(p)
                assert int(outcome[1]) < 0, outcome
                invalid.append(outcome)
        with session(exe, 'rwn', url('srtp', '127.0.0.1', r, c), 'srtp_out_suite=unknown',
                     'srtp_out_params=' + KEY) as p:
            assert line(p) == ['open', str(-errno.EINVAL)]
        opts = [f'srtp_{direction}_{field}={value}' for direction in ('in', 'out')
                for field, value in [('suite', SUITE), ('params', KEY)]]
        with session(exe, 'rwn', url('srtp', '127.0.0.1', r, c, '&pkt_size=1200'), *opts) as p, session(exe, 'crypto') as cipher:
            opened = line(p)
            assert opened[1] == '0' and opened[4:] == ['1186', '1', '1'], opened
            key(cipher)
            for pkt, sock, dest in [(media(), r, opened[2]), (control(), c, opened[3])]:
                expected = bytes.fromhex(seal(cipher, pkt)[2])
                assert request(p, 'w' + pkt.hex()) == ['write', str(len(expected))]
                assert sock.recv(1024) == expected
                sock.sendto(expected[:-1] + bytes([expected[-1] ^ 1]), ('127.0.0.1', int(dest)))
                sock.sendto(expected, ('127.0.0.1', int(dest)))
                received(p, 400, pkt)
            assert request(p, 'q') == ['close', '0']
    return invalid


def retry_pair(exe, mode):
    with ExitStack() as stack:
        reserve, occupied = neighbors(stack)
        first = reserve.getsockname()[1]
        reserve.close()
        data, control_peer = peer(stack), peer(stack)
        dest = (f'rtp://127.0.0.1:{data.getsockname()[1]}?rtcpport={control_peer.getsockname()[1]}'
                f'&localrtpport={first}')
        with session(exe, 'wn', dest) as p:
            opened = line(p)
            assert opened[:2] == ['open', '0'] and int(opened[3]) == int(opened[2]) + 1, opened
            assert int(opened[2]) != first
            if mode == 'vive':
                # The unsuccessful first pair no longer owns the media port.
                replacement = peer(stack, port=first)
                assert replacement.getsockname()[1] == first
            assert request(p, 'w' + media().hex()) == ['write', str(len(media()))]
            assert data.recv(1024) == media()
            assert request(p, 'q') == ['close', '0']

def fec(exe):
    with ExitStack() as stack:
        r, c, col, row = neighbors(stack, (0, 1, 2, 4))
        endpoint = url('rtp', '127.0.0.1', r, c, '&fec=prompeg=l=4:d=4')
        with session(exe, 'wn', endpoint) as p:
            opened = line(p)
            assert opened[:2] == ['open', '0'], opened
            data = [media(i, bytes((i * k + k * k) & 255 for k in range(188)), kind=33) for i in range(33)]
            for pkt in data:
                assert request(p, 'w' + pkt.hex()) == ['write', str(len(pkt))]
                assert r.recv(1000) == pkt
            # RTP sends the data first. A later FEC validation failure is
            # reported to the caller without taking back that datagram.
            bad = media(33, bytes(188), kind=96)
            assert request(p, 'w' + bad.hex()) == ['write', str(-errno.EINVAL)]
            assert r.recv(1000) == bad
            assert request(p, 'w' + control().hex()) == ['write', str(len(control()))]
            assert c.recv(1000) == control()
            assert request(p, 'q') == ['close', '0']
        samples = []
        for sock, amount, step, marker in [(row, 8, 1, 0x40), (col, 5, 4, 0)]:
            first_seq = None
            for i in range(amount):
                packet = sock.recv(1000)
                seq = int.from_bytes(packet[2:4], 'big')
                if first_seq is None:
                    first_seq = seq
                assert seq == (first_seq + i) & 65535
                assert packet[24:28] == bytes([marker, step, 4, 0])
                base = int.from_bytes(packet[12:14], 'big')
                components = [data[base + n * step] for n in range(4)]
                parity = bytes(functools.reduce(operator.xor, at) for at in zip(*[item[12:] for item in components]))
                assert packet[28:] == parity
                samples.append(packet[:2] + packet[4:])
        return samples


def mux(target, exe):
    samples = tuple(range(-150, 150))
    little = struct.pack('<' + 'h' * len(samples), *samples)
    network = struct.pack('!' + 'h' * len(samples), *samples)
    summary = []
    for secured in (False, True):
        with ExitStack() as stack:
            r, c = neighbors(stack)
            endpoint = url('srtp' if secured else 'rtp', '127.0.0.1', r, c, '&pkt_size=212')
            opts = ['-srtp_out_suite', SUITE, '-srtp_out_params', KEY] if secured else []
            args = [target / 'ffmpeg', '-nostdin', '-v', 'error', '-f', 's16le', '-ar', '8000', '-ac', '1',
                    '-i', 'pipe:0', '-c:a', 'pcm_s16be', '-f', 'rtp', '-payload_type', '96', '-ssrc', '12345',
                    '-seq', '321', '-rtpflags', 'skip_rtcp', *opts, endpoint]
            subprocess.run(args, input=little, stdout=subprocess.PIPE, check=True)
            packets = []
            with session(exe, 'crypto') as p:
                key(p)
                while select.select([r], [], [], 0.2)[0]:
                    pkt = r.recv(1500)
                    if secured:
                        decoded = recover(p, pkt)
                        assert decoded[1] == '0', decoded
                        pkt = bytes.fromhex(decoded[3])[:int(decoded[2])]
                    packets.append(pkt)
            assert b''.join(pkt[12:] for pkt in packets) == network
            stamp = int.from_bytes(packets[0][4:8], 'big')
            for i, pkt in enumerate(packets):
                assert int.from_bytes(pkt[2:4], 'big') == 321 + i and pkt[8:12] == struct.pack('!I', 12345)
                assert int.from_bytes(pkt[4:8], 'big') == stamp
                stamp = (stamp + (len(pkt) - 12) // 2) & 0xffffffff
            summary.append([len(packet) for packet in packets])
    return summary

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('build', type=Path, help='directory containing stock/ and vive/ configured builds')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        results = []
        for mode in ('stock', 'vive'):
            target = (args.build / mode).resolve()
            fate = build_client(target, target / 'src/libavformat/tests/srtp.c', Path(tmp) / (mode + '-fate'))
            actual = subprocess.check_output([fate])
            assert actual == (target / 'src/tests/ref/fate/srtp').read_bytes()
            client = build_client(target, HERE / 'observe.c', Path(tmp) / mode)
            crypt = packets(client)
            invalid = net(client)
            retry_pair(client, mode)
            parity = fec(client)
            media_cli = mux(target, client)
            results.append((crypt, invalid, parity, media_cli))
            print(f'{mode}: FFmpeg FATE vectors, RFC 3711 key schedule, {len(crypt)} packet histories, '
                  f'IPv4/IPv6 RTP/RTCP and SRTP peers, {len(parity)} independent Pro-MPEG parity packets, and real RTP/SRTP audio muxing passed.', flush=True)
        assert results[0] == results[1], 'RTP/SRTP stock and checked observations differed'


if __name__ == '__main__':
    main()
