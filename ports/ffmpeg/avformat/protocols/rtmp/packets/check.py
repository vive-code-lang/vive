"""Compare RTMP chunk histories and AMF0 against stock and an independent wire encoder."""
import argparse
import random
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[3]))
from avformat.protocols.rtp.check import build_client
from upstream.avclient import client_link


def text(value, long=False):
    return (b'\x0c' + struct.pack('!I', len(value)) if long else b'\x02' + struct.pack('!H', len(value))) + value


def obj(fields, mixed=False):
    prefix = b'\x08\xff\xff\xff\xff' if mixed else b'\x03'
    return prefix + b''.join(struct.pack('!H', len(key)) + key + value for key, value in fields) + b'\x00\x00\x09'


def array(values):
    return b'\x0a' + struct.pack('!I', len(values)) + b''.join(values)


def amf_cases():
    atoms = [b'', b'\x05', b'\x09', b'\x00' + struct.pack('!d', -1.25), b'\x00' + bytes.fromhex('7ff0000000000001'),
             b'\x01\x00', b'\x01\xff', text(b''), text(b'key'), text(b'key', True), text(b'abcdefghij'),
             b'\x0b' + bytes(range(10)), b'\x04', b'\x06', b'\x07', b'\x7f']
    tagged = []
    for x in atoms:
        tagged.extend([x, array([x]), obj([(b'key', x)]), obj([(b'other', x), (b'key', text(b'done'))], True)])
    nested = array([obj([(b'parent', array([obj([(b'child', text(b'inner'))])]))]), b'\x05'])
    tagged.extend([nested, nested + obj([(b'key', text(b'found'))]),
                   obj([(b'key', b'\x02\x00\x05x')])[:-3],
                   obj([(b'x', nested), (b'key', b'\x01\x01')]),
                   b'\x0a\xff\xff\xff\xff\x05', b'\x03\x00\x00\x7f', b'\x02\xff\xff',
                   b'\x03' * 3, text(bytes(range(26)))])
    inputs = set()
    for entry in tagged:
        for end in range(len(entry) + 1):
            inputs.add(entry[:end])
        inputs.add(entry + b'\x05')
    rng = random.Random(1935)
    for _ in range(90):
        inputs.add(bytes(rng.randrange(16) for _ in range(rng.randrange(36))))
    return sorted(inputs)


def amf_history(exe, values):
    lines = subprocess.check_output([exe, 'amf'], input=b'\n'.join(x.hex().encode() for x in values) + b'\n').splitlines()
    wire = (b'\x01\xff\x00' + bytes.fromhex('7ff800000000fa31') + text(b'media') + text(b'left') +
            text(b'right') + text(b'') + b'\x0a\x00\x00\x00\x04\x03\x00\x01x\x05\x00\x00\x09')
    assert bytes.fromhex(lines[0].decode()) == wire
    assert len(lines) == len(values) + 1
    tags = {inp: (int(row.split()[1]), int(row.split()[2])) for inp, row in zip(values, lines[1:])}
    assert tags[text(b'key')] == (-1, 1) and tags[text(b'key') + b'\x05'] == (6, 1)
    return lines


def basic(ch, mode):
    high = mode << 6
    if ch < 64:
        return bytes([high | ch])
    if ch < 320:
        return bytes([high, ch - 64])
    return bytes([high | 1]) + struct.pack('<H', ch - 64)


def encode(messages, chunk):
    state, output = {}, bytearray()
    for ch, kind, stamp, stream, data in messages:
        mode, time = 0, stamp
        if ch in state:
            before, old_stream, old_kind, old_len, old_field = state[ch]
            if stamp >= before and stream == old_stream:
                mode, time = 1, stamp - before
                if (kind, len(data)) == (old_kind, old_len):
                    mode = 3 if min(time, 0xffffff) == old_field else 2
        field = min(time, 0xffffff)
        out = basic(ch, mode)
        if mode < 3:
            out += field.to_bytes(3, 'big')
        if mode < 2:
            out += len(data).to_bytes(3, 'big') + bytes([kind])
        if mode == 0:
            out += struct.pack('<I', stream)
        ext = struct.pack('!I', time) if field == 0xffffff else b''
        out += ext
        state[ch] = stamp, stream, kind, len(data), field
        output.extend(out)
        for i in range(0, len(data), chunk):
            if i:
                output.extend(basic(ch, 3) + ext)
            output.extend(data[i:i+chunk])
    return bytes(output)


def read(exe, path, data, chunk, first=0):
    path.write_bytes(data)
    return subprocess.check_output([exe, 'read', path, str(chunk), str(first)]).splitlines()


def write(exe, path, packets, chunk):
    lines = ''.join(f'{ch} {kind} {stamp} {stream} {raw.hex()}\n' for ch, kind, stamp, stream, raw in packets)
    events = subprocess.check_output([exe, 'write', path, str(chunk)], input=lines.encode()).splitlines()
    return path.read_bytes(), events


def observations(exe, path, mode):
    messages = [(3, 20, 1000, 42, b'abcdefghi'), (3, 20, 1010, 42, b'ABCDEFGHI'),
                (3, 20, 1020, 42, b'123456789'), (3, 20, 1031, 42, b'........?'),
                (3, 18, 1032, 42, b'x'), (3, 18, 50, 7, b'seek'), (3, 18, 51, 7, b''),
                (7, 8, 0xffffff, 0xff001122, bytes(range(37))), (7, 8, 0x2000000, 0xff001122, b'abcdef'),
                (7, 8, 0x3000001, 0xff001122, b'ghijkl')]
    encoded = encode(messages, 4)
    actual, events = write(exe, path, messages, 4)
    assert actual == encoded, (mode, actual.hex(), encoded.hex())
    decoded = read(exe, path, encoded, 4)
    assert decoded == read(exe, path, encoded, 4, 1)
    for packet, line in zip(messages, decoded):
        col = line.split()
        ch, kind, stamp, stream, payload = packet
        assert (int(col[2]), int(col[3]), int(col[4]), int(col[6]), int(col[7])) == (ch, kind, stamp, stream, len(payload))
        assert (bytes.fromhex(col[10].decode()) if len(col) == 11 else b'') == payload
    interleave = [(3, 20, 12, 0, b'abcdefgh'), (4, 8, 51, 1, b'wire')]
    x, y = [encode([p], 4) for p in interleave]
    multiplex = x[:16] + y + x[16:]
    mixed = read(exe, path, multiplex, 4)
    assert mixed[0].endswith(b'77697265') and mixed[1].endswith(b'6162636465666768')
    mismatch = x[:16] + basic(3, 1) + b'\x00\x00\x05\x00\x00\x03\x09'
    short = [read(exe, path, mismatch[:i], 4) for i in range(len(mismatch) + 1)]
    assert int(short[-1][0].split()[1]) == -1094995529
    wide = [(ch, 20, 3, 0, bytes(range(15))) for ch in [63, 64, 319, 320, 65599]]
    legal = encode(wide, 4)
    wide_read = read(exe, path, legal, 4)
    assert [int(x.split()[2]) for x in wide_read[:-1]] == [p[0] for p in wide]
    candidate_out, _ = write(exe, path, wide, 4)
    if mode == 'vive':
        assert candidate_out == legal
        maximum = [(65599, 9, 0xffffffff, 0xfedcba98, bytes(range(29)))]
        packet, _ = write(exe, path, maximum, 3)
        assert packet == encode(maximum, 3)
        assert read(exe, path, packet, 3)[0].endswith(maximum[0][4].hex().encode())
    return events, decoded, mixed, short, wide_read


def debug_history(build, target, output):
    cmd = client_link(target)
    cmd[cmd.index('-o') + 1] = output
    cmd[1:1] = ['-I.', '-Isrc', '-I', str(build / 'link'), '-DDEBUG',
                str(target / 'src/libavformat/rtmppkt.c'), str(HERE / 'observe.c')]
    subprocess.run(cmd, cwd=target, check=True)
    nested = obj([(b'key', array([text(b'child'), b'\x01\x01'])), (b'yes', b'\x05')])
    inputs = [(20, text(b'command') + b'\x00' + struct.pack('!d', -17.5) + b'\x05' + nested),
              (18, obj([(b'mixed', obj([(b'x', text(b'long', True))], True))])),
              (5, bytes.fromhex('00080000')), (6, bytes.fromhex('ffff0000')), (3, b'abc'),
              (9, b'video'), (8, b'audio'), (22, b'metadata'), (98, b'unknown')]
    cases = ''.join(f'{kind} {data.hex()}\n' for kind, data in inputs).encode()
    return subprocess.check_output([output, 'debug'], input=cases)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('build', type=Path)
    args = parser.parse_args()
    inputs = amf_cases()
    with tempfile.TemporaryDirectory() as tmp:
        runs = []
        for mode in ('stock', 'vive'):
            exe = build_client((args.build / mode).resolve(), HERE / 'observe.c', Path(tmp) / mode)
            values = amf_history(exe, inputs)
            chunks = observations(exe, Path(tmp) / 'wire', mode)
            debug = debug_history(args.build.resolve(), (args.build / mode).resolve(), Path(tmp) / (mode + '-debug'))
            runs.append((values, chunks, debug))
            print(f'{mode}: {len(inputs)} AMF inputs, typed value and field outputs, all chunk formats, '
                  'interleaved streams, extended timestamps, short frames and large stream IDs exercised.', flush=True)
        a,b = runs
        for i,(left,right) in enumerate(zip(a[0],b[0])):
            assert left == right, (inputs[i-1].hex(),left,right)
        assert a[1] == b[1], 'packet metadata or partial-read state differs'
        assert a[2] == b[2], (a[2], b[2])


if __name__ == '__main__':
    main()
