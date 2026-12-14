"""Exercise borrowed interior byte queries, full hash collisions and allocation refusal."""
import argparse
from functools import cache
from importlib import import_module
from pathlib import Path
import os
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
sys.path.insert(0, str(CORE.parent))
from core.tests.integration.reference_cases import Call, check_calls

digest = import_module("core.bench.derived-keys.check").digest
BACKING = import_module("core.bench.hash-storage.hash_backing").BACKING
BIN = CORE / ".lake/build/bin"
MASK = (1 << 64) - 1
SEED = 14695981039346656037
PRIME = 1099511628211


def packed_hash(key):
    words = [int.from_bytes(key[i:i + 8].ljust(8, b'\0'), 'big') for i in range(0, len(key), 8)]
    return digest([len(words), *words, len(key)])


def colliding_keys():
    state = (SEED ^ 2) * PRIME & MASK
    def pair(first):
        second = ((state ^ first) * PRIME & MASK) ^ 1397
        return struct.pack(">QQ", first, second)
    keys = [pair(i) for i in (1, 2, 3)]
    assert len(set(keys)) == 3 and len({packed_hash(k) for k in keys}) == 1
    return keys


def fold(h, values):
    for v in values:
        h = (h * 33 + v) & MASK
    return h


def wire(keys):
    return b''.join(bytes([len(key)]) + key for key in keys)


@cache
def build(kind, data, reserve):
    entries = {}
    pos = ordinal = 0
    backing = BACKING[kind.removeprefix('window_')]
    room = backing.reserve(reserve)
    allocations = backing.allocations if room else 0
    while pos < len(data):
        n = data[pos]
        start, pos = pos + 1, pos + 1 + n
        if pos > len(data):
            return False, entries, allocations
        key = data[start:pos]
        allocations += int(bool(key)) + int(kind == 'window_map')
        if key not in entries:
            if len(entries) == room:
                allocations += backing.allocations
                room = backing.grow(room)
            entries[key] = ordinal
        ordinal += 1
    return True, entries, allocations


def expected(kind, case):
    removal = kind.startswith('remove_')
    kind = kind.removeprefix('remove_')
    data, query, start, n, reserve, deny = case
    valid = start <= len(query) and n <= len(query) - start
    key = query[start:start + n]
    if kind == 'window_hash':
        return valid, packed_hash(key) if valid else 0, 0, query
    built, entries, attempts = build(kind, data, reserve)
    if 0 <= deny < attempts:
        return False, 0, deny + 1, query
    if not built:
        return False, 0, attempts, query
    if not valid or key not in entries:
        return True, 31, attempts, query
    if removal:
        return True, entries[key] if kind == 'window_map' else n, attempts, query
    h = fold(7, [n, *key])
    if kind == 'window_map':
        value = entries[key]
        h = fold(h, [value, value ^ 90, value])
    after = bytearray(query)
    if n:
        after[start] ^= 255
    return True, h, attempts, bytes(after)


def cases():
    a, b, c = colliding_keys()
    bounds = [bytes(range(n)) for n in (0, 1, 6, 7, 8, 9, 15, 16, 17, 31)]
    groups = [[], [b'', b'a', b'a\0', b'\0', b'\0\0', b'\xff'], bounds,
              [a, b, a, b'prefix', b'prefix\0', b'', b'\xff' * 9],
              [bytes((i, i ^ 90)) for i in range(10)]]
    rows = set()
    for keys in groups:
        data = wire(keys)
        for i, key in enumerate(dict.fromkeys([*keys, *bounds, a, b, c, b'missing', b'\xff' * 8])):
            pad = bytes([0xa5]) * (1 + i % 9)
            q = pad + key + b'\x9c!'
            for start, n in [(len(pad), len(key)), (0, len(q)), (len(q), 0),
                             (len(q) + 1, 0), (len(pad), MASK), (MASK, 1)]:
                for reserve in (0, len(keys)):
                    rows.add((data, q, start, n, reserve, -1))
        # Deny every setup allocation and the first possible allocation after setup.
        key = keys[0] if keys else b'x'
        for reserve in (0, len(keys)):
            attempts = max(build(k, data, reserve)[2] for k in ('window_map', 'window_set'))
            # Exercise each backing allocation ordinal even when the table stays empty.
            attempts = max(attempts, *(backing.allocations for backing in BACKING.values()))
            for deny in range(attempts + 2):
                rows.add((data, b'p' + key + b'q', 1, len(key), reserve, deny))
    for data in (b'\x08abc', b'\x01q\xffshort'):
        for deny in (-1, 0, 1, 2, 3):
            rows.add((data, b'query', 0, 1, 2, deny))
    return sorted(rows)


def check(sanitize):
    rows = cases()
    source = HERE / 'probe.vive'
    with tempfile.TemporaryDirectory() as directory:
        tmp = Path(directory)
        for collection, get, take in (
            ('HashMap<PackedBytes,word>', 'map_get_key_value_bytes<word> view query key value', 'map_remove<PackedBytes,word> table key removed'),
            ('HashSet<PackedBytes>', 'set_get_bytes view query key', 'set_erase<PackedBytes> table key'),
        ):
            bad = tmp / 'aliased-removal.vive'
            imports = ('std.packed_bytes (PackedBytes)\n'
                       'import std.owned_hash_map (HashMap, map_get_key_value_bytes, map_remove)\n'
                       'import std.owned_hash_set (HashSet, set_get_bytes, set_erase)')
            bad.write_text(f"import {imports}\nproc bad in table:{collection} query:bytes ok = err =\n"
                           f"  locals view:ref<{collection}> key:ref<PackedBytes> value:ref<word> removed:word\n"
                           f"  ref.local view table\n  call {get} else miss\n"
                           f"  call {take} -> miss miss\nmiss:\n  return err\nend\n")
            checked = subprocess.run([BIN / 'vive', 'check', bad], capture_output=True, text=True)
            assert checked.returncode and 'live read span or reference' in checked.stderr, checked.stderr
        selected = []
        for kind in ('window_hash', 'window_map', 'window_set', 'remove_window_map', 'remove_window_set'):
            samples = rows if kind != 'window_hash' else sorted({(b'', q, p, n, 0, -1)
                    for _, q, p, n, _, _ in rows})
            (tmp / 'unit.c').write_bytes(subprocess.check_output([BIN / 'nativeC', 'export', source, kind, 'vive_probe']))
            flags = ['-fsanitize=address,undefined', '-fno-omit-frame-pointer'] if sanitize else []
            if kind == 'window_hash':
                flags.append('-DRAW_HASH')
            exe = tmp / kind
            subprocess.run([os.environ.get('CC', 'cc'), '-O2', '-std=c11', *flags, '-I', CORE / 'runtime',
                            '-I', tmp, HERE / 'audit.c', '-o', exe], check=True)
            inputs = b''.join(struct.pack('=5Qq', len(d), len(q), p, n, r, deny) + d + q
                             for d, q, p, n, r, deny in samples)
            actual = subprocess.check_output([exe], input=inputs).decode().splitlines()
            for i, (row, line) in enumerate(zip(samples, actual, strict=True)):
                ok, h, calls, after = expected(kind, row)
                result = f'{int(ok)} {h} {calls} {after.hex() or "-"}'
                assert result == line, (kind, row, line, result)
                if i % max(1, len(samples) // 48) == 0:
                    data, query, p, n, r, deny = row
                    args = ('hex:' + query.hex(), p, n)
                    if kind == 'window_hash':
                        after = None
                    else:
                        args = ('hex:' + data.hex(), *args, r)
                    selected.append(Call(kind, args, h if ok else None, after=after, deny=deny, fuel=1_500_000))
            print(f'{len(samples)} {kind} native cases passed', flush=True)
        check_calls(source, selected, CORE)
        print(f'{len(selected)} reference cases passed')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--sanitize', action='store_true')
    check(parser.parse_args().sanitize)
