"""Compare the public Base64 ABI, including writes past the returned prefix."""
import argparse
import base64
import ctypes as C
import itertools
import random
import re
import subprocess
from pathlib import Path


def load(path):
    lib = C.CDLL(str(path.resolve()))
    lib.av_base64_decode.argtypes = [C.c_void_p, C.c_void_p, C.c_int]
    lib.av_base64_decode.restype = C.c_int
    lib.av_base64_encode.argtypes = [C.c_void_p, C.c_int, C.c_void_p, C.c_int]
    lib.av_base64_encode.restype = C.c_void_p
    return lib


def call(lib, decode, payload, target, capacity, size):
    # The tail is writable storage with a second terminator, so aliases that
    # overwrite the initial NUL can continue reading just as a C caller can.
    src = 48
    arena = (C.c_ubyte * (src + len(payload) * 3 + 160))()
    arena[:] = b'!' * len(arena)
    arena[src:src + len(payload)] = payload
    arena[src + len(payload)] = arena[-1] = 0
    address = C.addressof(arena)
    dst = address + target if target is not None else None
    if decode:
        result = lib.av_base64_decode(dst, address + src, capacity)
    else:
        result = lib.av_base64_encode(dst, capacity, address + src, size)
        if result is not None:
            result -= address
    return result, bytes(arena)


def compare(stock, checked):
    count = [0, 0]

    def one(decode, payload, target, capacity, size=None):
        args = (decode, payload, target, capacity, len(payload) if size is None else size)
        expected = call(stock, *args)
        actual = call(checked, *args)
        if actual != expected:
            idx = next((i for i, (a, b) in enumerate(zip(expected[1], actual[1])) if a != b), None)
            raise ValueError(f'{args!r}: stock={expected[0]}, checked={actual[0]}, first different byte={idx}')
        count[decode] += 1

    rng = random.Random(1950)
    for n in (0, 1, 2, 3, 4, 8, 11, 12, 15, 16, 17, 31, 32, 65):
        data = rng.randbytes(n)
        encoded = base64.b64encode(data)
        out = 49 + len(encoded)
        for cap in {0, 1, len(encoded), len(encoded) + 1, len(encoded) + 11}:
            for where in (out, 48, 47, 50, 54):
                one(False, data, where, cap)
        for candidate in (encoded, encoded.rstrip(b'='), encoded + b'=ignored'):
            for cap in {0, 1, 2, 3, 4, n, n + 5}:
                for where in (out, None, 44, 47, 48, 49, 52, 56):
                    one(True, candidate, where, cap)

    for digit, mark, cap in itertools.product(range(17), (0, 61, 33, 128, 255), range(15)):
        data = b'AQUa' * 7
        src = data[:digit] + bytes([mark]) + data[digit + 1:]
        for offset in (0, 47, 48, 52, 54):
            one(True, src, offset, cap)
    for byte in range(256):
        for pos in range(4):
            one(True, b'TWFu' + b'A' * pos + bytes([byte]) + b'AA', 95, 17)
    for n in (-2, -1, 1073741823, 1073741824, 2147483647):
        one(False, b'abc', 80, 1, n)
    for _ in range(300):
        data = rng.randbytes(rng.randrange(80))
        src = base64.b64encode(data)
        where = rng.randrange(32, 64)
        one(True, src, where, rng.randrange(120))
        one(False, data, where, len(src) + 1)
    print(f'{count[0]} encode and {count[1]} decode calls matched including the entire backing allocation')


def compare_data(stock, checked):
    def read(ffmpeg, text):
        command = [ffmpeg, '-v', 'error', '-f', 'data', '-i',
                   'data:application/octet-stream;base64,' + text, '-map', '0:0',
                   '-c', 'copy', '-f', 'data', 'pipe:1']
        p = subprocess.run(command, capture_output=True)
        return p.returncode, p.stdout, re.sub(rb' @ 0x[0-9a-f]+\]', b']', p.stderr)

    comparisons = 0
    for payload in (b'hello', bytes(range(256))):
        encoded = base64.b64encode(payload).decode()
        for text in (encoded, encoded.rstrip('='), encoded + '=ignored', 'A', 'AA',
                     'AA=A', encoded[:4] + '!' + encoded[5:]):
            expected, got = (read(tool, text) for tool in (stock, checked))
            if got != expected or text == encoded and (got[0] != 0 or got[1] != payload):
                raise ValueError((text, expected, got))
            comparisons += 1
    print(f'{comparisons} data: protocol exit codes, payloads and diagnostics matched')


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('stock', type=Path)
    p.add_argument('checked', type=Path)
    p.add_argument('--commands', nargs=2, type=Path, metavar=('STOCK_FFMPEG', 'CHECKED_FFMPEG'))
    args = p.parse_args()
    compare(load(args.stock), load(args.checked))
    if args.commands:
        compare_data(*args.commands)
