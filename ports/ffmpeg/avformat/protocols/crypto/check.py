"""Compare FFmpeg's crypto URL streams with stock callbacks and independent AES-CBC ciphertext."""
import argparse
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2]))
from avformat.protocols.check import capture, observer, verify_callbacks
from avformat.protocols.crypto.build import MODULES

KEY = bytes(range(16)).hex()
IV = bytes(reversed(range(16))).hex()
OPTIONS = ['opt:key=' + KEY, 'opt:iv=' + IV]


def cipher(data, *, pad=True):
    args = ['openssl', 'enc', '-aes-128-cbc', '-nosalt', '-K', KEY, '-iv', IV]
    return subprocess.run(args + ([] if pad else ['-nopad']), input=data, capture_output=True, check=True).stdout


def read_bytes(record):
    return b''.join(bytes.fromhex(row.split()[2].decode()) for row in record.splitlines()
                    if row.startswith(b'read ') and int(row.split()[1]) > 0)


def histories(exe, work):
    url = 'crypto:' + str(work / 'encrypted')
    path = work / 'encrypted'
    result = []
    for parts in [(), ('a',), ('x' * 15,), ('1234567890abcdef',), ('x' * 15, 'yy'),
                  ('one', 'two' * 11, 'last'), ('z' * 4110, 'yy', 'a' * 4101)]:
        rec = capture([exe, url, *OPTIONS, 'write', *('w' + text for text in parts)])
        plain = ''.join(parts).encode()
        assert rec[0] == 0 and path.read_bytes() == cipher(plain), (tuple(map(len, parts)), rec)
        result.append(rec)
        rec = capture([exe, url, *OPTIONS, 'r0', 'r1', 'r5', 'r17', *(['r9000'] * 6), 'r1'])
        assert rec[0] == 0 and read_bytes(rec[1]) == plain, (tuple(map(len, parts)), rec)
        result.append(rec)
    # Exercise short tails and noncanonical padding independently of the writer.
    for ciphertext in [b'', b'short', cipher(b'abc') + b'trailing',
                       *[cipher(b'p' * 31 + bytes([tail]), pad=False) for tail in (0, 1, 8, 16, 17, 255)]]:
        path.write_bytes(ciphertext)
        result.append(capture([exe, url, *OPTIONS, 'r32', 'r32', 'r1']))
    data = bytes(range(251)) * 39
    path.write_bytes(cipher(data))
    for prefix, opts in [('crypto:', OPTIONS), ('crypto+file:', OPTIONS),
                         ('crypto:', ['opt:decryption_key=' + KEY, 'opt:decryption_iv=' + IV])]:
        result.append(capture([exe, prefix + str(path), *opts, 'z', 'r13', 's0', 'r17', 's16', 'r5',
                               'c19', 'r31', 's4111', 'r37', 'e17', 'r31', 's90000', 's5', 'r16']))
    for opts in [[], ['opt:key=00', 'opt:iv=' + IV], ['opt:key=' + KEY, 'opt:iv=00'],
                 [*OPTIONS, 'opt:decryption_key=01']]:
        rec = capture([exe, url, *opts, 'r1'])
        assert b'open -' in rec[1], rec
        result.append(rec)
    result.append(capture([exe, url, *OPTIONS, 'write', 'wone', 's0', 'e1']))
    result.append(capture([exe, 'crypto:' + str(work / 'missing'), *OPTIONS, 'r1']))
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('build', type=Path)
    parser.add_argument('--cc', default=os.environ.get('CC', 'clang'))
    parser.add_argument('--portable', action='store_true', help='exercise the portable public AES implementation')
    args = parser.parse_args()
    build = args.build.resolve()
    if args.portable:
        os.environ['VIVE_PROTOCOL_TEST_PORTABLE'] = '1'
    verify_callbacks(build, {'crypto': [root for group in MODULES.values() for root in group]})
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        outcomes = []
        for mode in ('stock', 'vive'):
            exe = observer(build / mode, work / mode, build / 'link', args.cc)
            outcomes.append(histories(exe, work))
            if mode == 'vive':
                # Stock copies the unchecked default length into a 16-byte
                # directional IV on this seek. Compare the defined block to an
                # independent plaintext without executing its overflowing copy.
                fixture = b'0123456789abcdef' * 3
                path = work / 'oversized-default'
                path.write_bytes(cipher(fixture))
                args_iv = ['opt:key=' + KEY, 'opt:iv=' + IV + 'ff' * 16, 'opt:decryption_iv=' + IV]
                record = capture([exe, 'crypto:' + str(path), *args_iv, 'r13', 's0', 'r16'])
                assert record[0] == 0 and read_bytes(record[1]) == fixture[:13] + fixture[:16], record
            plain = bytes(range(251)) * 49
            src, dst = work / 'in', work / 'out'
            src.write_bytes(plain)
            cmd = [build / mode / 'ffmpeg', '-v', 'error', '-y']
            if args.portable:
                cmd += ['-cpuflags', '0']
            opts = ['-key', KEY, '-iv', IV]
            copy = ['-map', '0', '-c', 'copy', '-f', 'data']
            status = capture([*cmd, '-f', 'data', '-i', src, *copy, *opts, 'crypto:' + str(dst)])
            assert status[:2] == (0, b'') and dst.read_bytes() == cipher(plain), (mode, status)
            recovered = capture([*cmd, *opts, '-f', 'data', '-i', 'crypto:' + str(dst), *copy, 'pipe:1'])
            assert recovered[:2] == (0, plain), (mode, recovered[:1], recovered[2])
            outcomes[-1].append(tuple(re.sub(rb'0x[0-9a-f]+', b'<address>', s) for s in (status[2], recovered[2])))
        for i, (stock, vive) in enumerate(zip(*outcomes)):
            assert stock == vive, (i, stock, vive)
        print(f'{len(outcomes[0]) - 1} crypto URL histories matched. Both ffmpeg commands matched the independent AES-CBC stream and stock diagnostics.')


if __name__ == '__main__':
    main()
