"""Check RTMPE hashing, key exchange, signatures and encrypted full-duplex socket traffic."""
import argparse
import errno
import hashlib
import hmac
from pathlib import Path
import socket
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[3]))
from avformat.protocols.rtp.check import line, request, session
from avformat.protocols.rtmp.packets.peer import exact
from upstream.avclient import client_link

# RFC 2409 oakley group 2 used on the RTMPE wire.
P = int('FFFFFFFFFFFFFFFFC90FDAA22168C234C4C6628B80DC1CD129024E088A67CC74020BBEA63B139B22514A08798E3404DD'
        'EF9519B3CD3A431B302B0A6DF25F14374FE1356D6D51C245E485B576625E7EC6F44C42E9A637ED6B0BFF5CB6F406B7ED'
        'EE386BFB5A899FA5AE9F24117C4B1FE649286651ECE65381FFFFFFFFFFFFFFFF',16)


def digest(key, data):
    return hmac.new(key,data,hashlib.sha256).digest()


class RC4:
    def __init__(self, key):
        self.table = list(range(256))
        j = 0
        for i in range(256):
            j = (j + self.table[i] + key[i % len(key)]) & 255
            self.table[i], self.table[j] = self.table[j], self.table[i]
        self.i = self.j = 0

    def apply(self, data):
        out = bytearray(data)
        s = self.table
        for p in range(len(out)):
            self.i = (self.i + 1) & 255
            self.j = (self.j + s[self.i]) & 255
            i,j = self.i,self.j
            s[i],s[j] = s[j],s[i]
            out[p] ^= s[(s[i]+s[j])&255]
        return bytes(out)


def primitives(exe):
    output = subprocess.check_output([exe]).splitlines()
    data = bytes((17*i+31)&255 for i in range(96))
    key = bytes(200-2*i for i in range(25))
    for event in output:
        words = event.split()
        if words[0] in (b'digest', b'alias'):
            gap = int(words[1])
            body = data if gap <= 0 else data[:gap] + data[gap+32:]
            assert words[2] == b'0' and bytes.fromhex(words[3].decode()) == digest(key,body)
        elif words[0] == b'position':
            i = int(words[1])
            assert int(words[2]) == sum(data[i*17:i*17+4])%(23+i)+i-3
        elif words[0] == b'signature':
            sig = bytes.fromhex(words[3].decode())
            assert (sig == data[:32]) == (int(words[1]) not in (8,9))
    return output


def encrypted(exe, scheme, checked):
    with socket.create_server(('127.0.0.1',0)) as listener:
        listener.settimeout(8)
        uri = 'ffrtmpcrypt://127.0.0.1:' + str(listener.getsockname()[1])
        with session(exe,uri,str(scheme)) as process, listener.accept()[0] as sock:
            sock.settimeout(4)
            assert line(process) == ['open','0']
            event = request(process, 'g')
            assert event[:2] == ['key','0']
            client = bytes.fromhex(event[2])
            assert 1 < int.from_bytes(client,'big') < P-1
            assert pow(int.from_bytes(client,'big'),(P-1)//2,P) == 1
            plain = b'plain-before-activation'
            assert request(process,'w'+plain.hex()) == ['write',str(len(plain)),plain.hex()]
            assert exact(sock,len(plain)) == plain
            sock.sendall(plain)
            assert request(process,'r'+str(len(plain))) == ['read',str(len(plain)),plain.hex()]
            for y in [0,1,P-1]:
                assert request(process,'k'+y.to_bytes(128,'big').hex()) == ['secret',str(-errno.EINVAL)]
            # Select the peer exponent independently, using a full-width shared
            # secret so that provider-level integer padding cannot mask key errors.
            for exponent in range(41,1000):
                value = pow(int.from_bytes(client,'big'),exponent,P)
                if value.bit_length() > 1016:
                    break
            peer = pow(2,exponent,P).to_bytes(128,'big')
            secret = value.to_bytes(128,'big')
            tx = RC4(digest(secret,peer)[:16])
            rx = RC4(digest(secret,client)[:16])
            tx.apply(bytes(1536));rx.apply(bytes(1536))
            assert request(process,'k'+peer.hex()) == ['secret','0']
            assert request(process,'a') == ['advance','0']
            for n in [1,17,256,511]:
                plaintext = bytes((i*39+n)&255 for i in range(n))
                wire = tx.apply(plaintext)
                expected_input = plaintext if checked else wire
                assert request(process,'w'+plaintext.hex()) == ['write',str(n),expected_input.hex()]
                assert exact(sock,n) == wire
                sock.sendall(rx.apply(plaintext))
                assert request(process,'r'+str(n)) == ['read',str(n),plaintext.hex()]
            sock.shutdown(socket.SHUT_WR)
            assert int(request(process,'r100')[1]) < 0
            assert request(process,'q') == ['close','0']


def dh_edges(exe, candidate):
    with session(exe, 'dh') as process:
        event = line(process)
        assert event[0] == 'public' and event[2] == '00' + event[1]
        y = int(event[1], 16)
        def exchange(peer, capacity=128):
            encoded = peer.to_bytes(max(1,(peer.bit_length()+7)//8), 'big')
            rv = request(process, str(capacity) + ' ' + encoded.hex())
            return int(rv[1]), bytes.fromhex(rv[2])
        for invalid in [0, 1, P - 1]:
            assert exchange(invalid)[0] == -errno.EINVAL
        # An out-of-range value congruent to 1 or 4 can pass the subgroup
        # exponentiation. Check the numeric range before accepting it.
        if candidate:
            for invalid in [P, P + 1, P + 4]:
                assert exchange(invalid)[0] == -errno.EINVAL
            exponent = 2
            while pow(y, exponent, P).bit_length() > 1016:
                exponent += 1
            peer = pow(2,exponent,P)
            expected = pow(y,exponent,P).to_bytes(128,'big')
            assert exchange(peer) == (128,expected) and expected[0] == 0
            assert exchange(peer,1) == (-errno.EINVAL, bytes([0xa5])*128)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('build',type=Path)
    args = parser.parse_args()
    outputs = []
    with tempfile.TemporaryDirectory() as tmp:
        for mode in ('stock','vive'):
            target = (args.build / mode).resolve()
            # The upstream FATE binary includes the private DH translation
            # unit to set a known private key for the reference vector.
            cmd = client_link(target)
            exe = Path(tmp)/(mode+'-dh')
            cmd[cmd.index('-o')+1] = exe
            cmd[1:1] = ['-I.', '-Isrc', '-I'+str((args.build/'link').resolve()),
                        '-I'+str((args.build/'link/provider-headers').resolve()),
                        str(target/'src/libavformat/tests/rtmpdh.c')]
            flags = subprocess.check_output(['pkg-config','--cflags','gmp' if '#define CONFIG_GMP 1' in
                                             (target/'config.h').read_text() else 'openssl'],text=True).split()
            cmd[1:1] = flags
            subprocess.run(cmd,cwd=target,check=True)
            expected = (target/'src/tests/ref/fate/rtmpdh').read_bytes()
            assert subprocess.check_output([exe]) == expected
            driver = Path(tmp)/mode
            driver_cmd = client_link(target)
            driver_cmd[driver_cmd.index('-o')+1] = driver
            driver_cmd[1:1] = ['-I.', '-Isrc', *flags, str(HERE/'observe.c')]
            subprocess.run(driver_cmd,cwd=target,check=True)
            dh_edges(driver, mode == 'vive')
            outputs.append(primitives(driver))
            for scheme in [0,1]:
                encrypted(driver,scheme,mode == 'vive')
            print(f'{mode}: DH FATE vectors, {len(outputs[-1])} digest/position/signature observations, '
                  'two independent Diffie-Hellman sessions and bidirectional RC4 traffic passed.',flush=True)
    assert outputs[0] == outputs[1]


if __name__ == '__main__':
    main()
