"""Check packed writes against independent byte encoding on exact-size unaligned views."""
import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from packed import CORE, DATA, LAYOUTS, MAX

PROCEDURE = """proc put_{layout} in dst:mutbytes offset:word value:word out?:word ok = out err =
  bytes.write dst offset {layout} value else failed
  set out offset
  return ok
failed:
  return err
end
"""
HOST = """#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
typedef bool store(uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
%s
static void verify(store *fn, size_t n, uint64_t offset, uint64_t value, bool ok, const uint8_t *expected) {
    static const uint8_t seed[] = {%s};
    uint8_t *storage = n ? malloc(n + 1) : NULL;
    uint8_t *data = n ? storage + 1 : NULL;
    uint64_t out = UINT64_C(123456789);
    if (n) { storage[0] = 0xda; memcpy(data, seed, n); }
    assert(fn(data, n, offset, value, &out) == ok);
    assert(out == (ok ? offset : UINT64_C(123456789)));
    if (n) assert(storage[0] == 0xda && memcmp(expected, data, n) == 0);
    free(storage);
}
int main(void) {
%s
}
"""


def corpus(layouts):
    for width, order, layout in layouts:
        mask = (1 << (8 * width)) - 1
        values = [0, mask, 0xeb4c5a39d681f207 & mask]
        if width != 8:
            values.extend([mask + 1, MAX])
        for size, offset in [(width, 0), (width+1, 1), (len(DATA), 2), (width-1, 0),
                             (width, 1), (0, 0), (width, MAX), (width, MAX-width+1)]:
            for value in values:
                initial = DATA[:size]
                ok = offset + width <= size and value <= mask
                expected = bytearray(initial)
                if ok:
                    expected[offset:offset+width] = value.to_bytes(width, order)
                yield 'put_' + layout, initial, offset, value, ok, bytes(expected)


def byte_text(data):
    return ','.join(map(str, data)) or '-'


def check(work, source, layouts, bin_dir, sanitize):
    rows = list(corpus(layouts))
    cases = work/'cases'
    cases.write_text('\n'.join(f'{name} {byte_text(src)} {offset} {value} {int(ok)} {byte_text(out)}'
        for name, src, offset, value, ok, out in rows))
    subprocess.run(['lake', 'env', 'lean', '--run', HERE/'packed-write.lean', source, cases], cwd=CORE, check=True)
    units, decls = [], []
    for _, _, layout in layouts:
        name = 'put_' + layout
        unit = work/(name + '.c')
        with unit.open('w') as output:
            subprocess.run([bin_dir/'nativeC', 'export', source, name, 'vive_'+name], stdout=output, check=True)
        units.append(unit)
        decls.append(f'store vive_{name};')
    calls = [f'    verify(vive_{name}, {len(src)}, UINT64_C({offset}), UINT64_C({value}), {int(ok)}, '
             + ('(const uint8_t[]){'+byte_text(out)+'}' if out else 'NULL') + ');'
             for name, src, offset, value, ok, out in rows]
    host = work/'host.c'
    host.write_text(HOST % ('\n'.join(decls), byte_text(DATA), '\n'.join(calls)))
    flags = ['-fsanitize=address,undefined','-fno-sanitize-recover=all'] if sanitize else []
    for order in ([], ['-U__BYTE_ORDER__']):
        exe = work/'host'
        subprocess.run([os.environ.get('CC', 'cc'), '-std=c11', '-O2', *flags, *order,
                        '-I', CORE/'runtime', host, *units, '-o', exe], check=True)
        subprocess.run([exe], check=True)
    return len(rows)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--bin-dir',type=Path,default=CORE/'.lake/build/bin')
    ap.add_argument('--sanitize',action='store_true')
    args = ap.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        work=Path(tmp)
        source=work/'store.vive'
        source.write_text('import storage\n'+'\n'.join(PROCEDURE.format(layout=x[2]) for x in LAYOUTS))
        count = check(work, source, LAYOUTS, args.bin_dir, args.sanitize)
        source.write_text('import storage\n'+PROCEDURE.format(layout='u24be').replace('dst:mutbytes','dst:bytes'))
        invalid = subprocess.run([args.bin_dir/'vive','check',source],text=True,capture_output=True)
        assert invalid.returncode == 1 and 'expected mutbytes, found bytes' in invalid.stderr, invalid
    print(f'packed writes: {count} cases matched reference, native, and forced portable byte order; read-only writer rejected')


if __name__ == '__main__':
    main()
