"""Check registered Pro-MPEG writers against independent row and column parity."""
import argparse
from contextlib import ExitStack
import errno
import functools
import operator
from pathlib import Path
import select
import struct
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2]))
from avformat.protocols.rtp.check import build_client, neighbors, session, line, request, INVALID


def source(i, payload):
    # Vary marker, CSRC and timestamp bits, and wrap the sequence number.
    ts = (0xabc00000 + i * 0x121) & 0xffffffff
    return (struct.pack('!BBHII', 0x80 | (i % 12), (128 if i % 3 == 0 else 0) | 33,
                        (65520 + i) & 65535, ts, 0x789abcde) +
            bytes((i + k * k + i * k) & 255 for k in range(payload)))


def parity(packets, base, step, count, row, seq):
    selected = [packets[base + ix * step] for ix in range(count)]
    fields = bytes(functools.reduce(operator.xor, vector) for vector in zip(*selected))
    size = len(selected[0]) - 12
    wire = bytearray(28 + size)
    wire[0] = 0x80 | (fields[0] & 63)
    wire[1] = 96 | (fields[1] & 128)
    wire[2:4] = struct.pack('!H', seq)
    wire[4:8] = selected[0][4:8]
    wire[12:14] = selected[0][2:4]
    wire[14:16] = struct.pack('!H', size if count % 2 else 0)
    wire[16] = 0x80 | fields[1]
    wire[20:24] = fields[4:8]
    wire[24:28] = bytes([0x40 if row else 0, step, count, 0])
    wire[28:] = fields[12:]
    return bytes(wire)


def matrix(exe, columns, rows, payload, reverse=False, random=False):
    observed = 0
    with ExitStack() as stack:
        base, col, row = neighbors(stack, (0, 2, 4))
        addr = 'prompeg://127.0.0.1:' + str(base.getsockname()[1])
        opts = [f'l={columns}', f'd={rows}']
        if reverse:
            opts.reverse()
        p = stack.enter_context(session(exe, addr, '0' if random else '1', *opts))
        opened = line(p)
        assert opened[:2] == ['open', '0'], opened
        if reverse:
            assert opened[-2:] == [str(columns), str(rows)], opened
        packets = [source(i, payload) for i in range(2 * columns * rows + 1)]
        seq = {False: 0, True: 0}
        for i, packet in enumerate(packets):
            assert request(p, 'w' + packet.hex()) == ['write', str(len(packet))]
            checks = []
            if i and i % columns == 0:
                checks.append((row, i - columns, 1, columns, True))
            index = i % (columns * rows)
            if i >= columns * rows and index % rows == 0:
                checks.append((col, i - index - columns * rows + index // rows, columns, rows, False))
            for sock, first, step, n, is_row in checks:
                wire = sock.recv(1500)
                actual_seq = int.from_bytes(wire[2:4], 'big')
                if random and seq[is_row] == 0:
                    assert 1 <= actual_seq <= 4096
                    seq[is_row] = actual_seq - 1
                seq[is_row] += 1
                assert wire == parity(packets, first, step, n, is_row, seq[is_row]), (columns, rows, i, wire.hex())
                observed += 1
        assert not select.select([row, col], [], [], 0)[0]
        assert request(p, 'q') == ['close', '0']
    return observed


def boundaries(exe):
    for port, opts in [('0', ()), ('65532', ()), ('12345', ('l=20', 'd=6')), ('12345', ('d=3',)),
                       ('12345', ('protocol_whitelist=prompeg',))]:
        with session(exe, 'prompeg://127.0.0.1:' + port, '1', *opts) as p:
            result = line(p)
            assert int(result[1]) < 0, result
    with session(exe, 'prompeg://127.0.0.1:21000', '1') as p:
        assert line(p)[1] == '0'
        for pkt in [b'', bytes(11), bytes(65548)]:
            assert request(p, 'w' + pkt.hex()) == ['write', str(INVALID)]
        malformed = bytes(30)
        assert request(p, 'w' + malformed.hex()) == ['write', str(-errno.EINVAL)]
        assert request(p, 'w' + source(0, 19).hex()) == ['write', str(-errno.EINVAL)]
        assert request(p, 'w' + source(0, 18).hex()) == ['write', '30']
        assert request(p, 'q') == ['close', '0']
    with session(exe, 'prompeg://127.0.0.1:21000', '1') as p:
        assert line(p)[1] == '0'
        assert request(p, 'w' + source(0, 65535).hex()) == ['write', '65547']
        assert request(p, 'q') == ['close', '0']


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('build', type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        for mode in ('stock', 'vive'):
            target = (args.build / mode).resolve()
            exe = build_client(target, HERE / 'observe.c', Path(tmp) / mode)
            count = 0
            for columns, rows, payload in [(4, 4, 0), (4, 7, 1), (7, 4, 15), (5, 5, 16), (20, 5, 188)]:
                count += matrix(exe, columns, rows, payload)
            count += matrix(exe, 4, 6, 31, random=True)
            if mode == 'vive':
                matrix(exe, 4, 6, 31, reverse=True)
            boundaries(exe)
            print(f'{mode}: {count} independently reconstructed repair packets matched across six matrices; '
                  'option errors, first-packet state and the full 16-bit payload boundary passed.', flush=True)


if __name__ == '__main__':
    main()
