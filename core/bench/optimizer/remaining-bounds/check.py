"""Check ordinary checked cursors against the Core machine and native exports."""
import argparse
import ctypes as ct
import os
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
MAX = (1 << 64) - 1
SENTINEL = 0xc001cafe
LENGTHS = (0, 1, 2, 3, 7, 8, 9, 15, 16, 17, 31, 64)


def cases(copy):
    for n in LENGTHS:
        src = bytes((37 * i + 11) % 256 for i in range(n))
        if copy:
            for m in sorted({0, 1, 7, 8, 9, max(0, n - 1), n, n + 1, n + 9}):
                dst = bytes((0xa5 + i) % 256 for i in range(m))
                written = m // 8 * 8 if m < n // 8 * 8 else min(n, m)
                yield 'copy_row_bench', src, dst, 0, 0, n if n <= m else None, src[:written] + dst[written:]
            continue
        indices = sorted({0, 1, n // 2, max(0, n - 1), n, n + 1, MAX - 1, MAX})
        for i in indices:
            for value in (0, 0x1234, 0xffff, 0x10000, MAX):
                count = (n - i) // 2 * 2 if i <= n else 0
                ok = i <= n and (count == 0 or value <= 0xffff)
                dst = bytearray(src)
                if ok and count:
                    dst[i:i + count] = value.to_bytes(2, 'big') * (count // 2)
                yield 'fill16', src, b'', i, value, count if ok else None, bytes(dst)
            for new in indices:
                ok = i + 4 <= n and new + 4 <= n
                result = int.from_bytes(src[new:new + 4], 'little') if ok else None
                yield 'redirected', src, b'', i, new, result, src
            result = int.from_bytes(src[i:i + 4], 'big') if i + 4 <= n else None
            yield 'underflow', src, b'', i, 0, result, src


def make_probe(original, work):
    # Resolve the original file's relative imports beside the temporary module.
    text = original.read_text()
    for line in original.read_text().splitlines():
        if line.startswith('import ') and line.endswith('.vive'):
            text = text.replace(line + '\n', 'import ' + os.path.relpath(original.parent / line[7:], work) + '\n', 1)
    probe = work / 'png-remaining-probe.vive'
    probe.write_text(text + """
proc copy_row_bench in src:bytes row:mutbytes out?:word ok = out err =
  call png_encode_copy_row src row ?
  bytes.len out src
  return ok
end
""")
    return probe


def limit_cases():
    for n in LENGTHS:
        src = bytes((37 * i + 11) % 256 for i in range(n))
        for cap in sorted({0, 1, 7, 8, 9, 15, 16, 17, n, n + 1, MAX}):
            for name in ('limited', 'changed_limit', 'changed_cursor', 'copied_limit'):
                start = cap if name == 'changed_cursor' else 0
                stop = min(n, cap) if name in ('limited', 'copied_limit') else n if name == 'changed_cursor' else cap
                total = 0
                if start <= stop <= n:
                    prefix = start + (stop - start) // 8 * 8
                    for i in range(start, prefix, 8):
                        total ^= int.from_bytes(src[i:i + 8], 'big')
                    for value in src[prefix:stop]:
                        total ^= value
                yield name, src, b'', cap, 0, total if start <= stop <= n else None, src


def reference(source, rows, core, work):
    def octets(data):
        return ','.join(map(str, data)) or '-'
    path = work / (source.stem + '.cases')
    with path.open('w') as out:
        for name, src, dst, i, v, result, after in rows:
            print(name, octets(src), octets(dst), i, v, '-' if result is None else result, octets(after), file=out)
    subprocess.run(['lake', 'env', 'lean', '--run', HERE / 'Reference.lean', source, path], cwd=core, check=True)


def shared_library(source, rows, args):
    units = []
    for name in sorted({r[0] for r in rows}):
        unit = args.work / (name + '.c')
        with unit.open('w') as f:
            subprocess.run([args.core / '.lake/build/bin/nativeC', 'export', source, name, 'vive_' + name], stdout=f, check=True)
        units.append(unit)
    output = args.work / (source.stem + '.so')
    subprocess.run([args.cc, '-O3', '-shared', '-fPIC', '-I', args.core / 'runtime', *units, '-o', output], check=True)
    return ct.CDLL(str(output))


def check_native(rows, image, control=False):
    for name, src, dst, i, value, result, after in rows:
        fn = getattr(image, 'vive_entry' if control else 'vive_' + name)
        fn.restype = ct.c_bool
        for offset in (1, 4, 7):
            def buffer(data):
                initial = bytes([0x93]) * offset + data + bytes([0x3f]) * 8
                store = (ct.c_uint8 * len(initial)).from_buffer_copy(initial)
                return store, ct.c_void_p(ct.addressof(store) + offset)
            source, first = buffer(src)
            dest, second = buffer(dst)
            args = [first, ct.c_size_t(len(src))]
            if name == 'copy_row_bench':
                args += [second, ct.c_size_t(len(dst))]
            else:
                args.append(ct.c_uint64(i))
                if name not in ('underflow', 'limited', 'changed_limit', 'changed_cursor', 'copied_limit'):
                    args.append(ct.c_uint64(value))
            out = ct.c_uint64(SENTINEL)
            ok = fn(*args, ct.byref(out))
            expected1 = after if name == 'fill16' else src
            expected2 = after if name == 'copy_row_bench' else dst
            assert (ok, out.value, bytes(source), bytes(dest)) == (
                result is not None, SENTINEL if result is None else result,
                bytes(buffer(expected1)[0]), bytes(buffer(expected2)[0])), (name, len(src), len(dst), i, value)
    print(f'Native matched {3 * len(rows)} return, output, source, destination and canary checks')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--core', type=Path, default=HERE.parents[2])
    parser.add_argument('--work', type=Path, required=True)
    parser.add_argument('--png', type=Path, help='unchanged FFmpeg port png_encode.vive')
    parser.add_argument('--cc', help='run native exports instead of Core')
    parser.add_argument('--control', type=Path, help='also check a native copy control shared library')
    args = parser.parse_args()
    args.work = args.work.resolve()
    args.work.mkdir(exist_ok=True, parents=True)
    sources = [(HERE / 'windows.vive', list(cases(False))), (HERE / 'limits.vive', list(limit_cases()))]
    if args.png:
        sources.append((make_probe(args.png.resolve(), args.work), list(cases(True))))
    for source, rows in sources:
        if args.cc:
            check_native(rows, shared_library(source, rows, args))
        else:
            reference(source, rows, args.core, args.work)
    if args.control:
        check_native(list(cases(True)), ct.CDLL(str(args.control.resolve())), control=True)
