"""Compare element-loop lowering with independent permutations and live words."""
import argparse
import itertools
import json
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
NATIVE = CORE / '.lake/build/bin/nativeC'
MASK = 2**64 - 1


def expected(n, start, stop, kind):
    cells = list(range(1, n + 1))
    cursor, item, next_, status = start, 90, 77, 1
    middle = kind == 4
    while middle or cursor < stop:
        middle = False
        if kind == 1:
            next_ = (cursor + 1) & MASK
            if cursor >= n or next_ >= n:
                status = 2
                break
            cells[cursor], cells[next_] = cells[next_], cells[cursor]
            cursor = next_
        else:
            if cursor >= n:
                status = 2
                break
            if kind == 2:
                cells[cursor], cursor = cursor, cells[cursor]
            elif kind == 5:
                cells[cursor], stop = stop, cells[cursor]
            else:
                cells[cursor], item = item, cells[cursor]
            if kind == 3:
                next_ += 1
            cursor += 2 if kind == 3 else 1
    h = cursor
    for word in (next_, stop, item, status, *reversed(cells)):
        h = (h * 257 + word) & MASK
    return h


def main(sanitize):
    cases = [(n, start, stop, kind) for n in range(7)
             for start, stop, kind in itertools.product((*range(n + 3), MASK),
                                                        (*range(n + 3), MASK), range(6))]
    with tempfile.TemporaryDirectory() as d:
        tmp = Path(d)
        unit = tmp / 'loops.c'
        unit.write_bytes(subprocess.check_output([NATIVE, 'export', HERE/'loops.vive', 'loops', 'vive_loops']))
        with unit.open('a') as f:
            f.write('''
#include <inttypes.h>
#include <stdio.h>
int main(void) {
  uint64_t n, start, stop, kind, result;
  while (scanf("%" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64, &n, &start, &stop, &kind) == 4) {
    if (!vive_loops(n, start, stop, kind, &result)) return 1;
    printf("%" PRIu64 "\\n", result);
  }
}
''')
        flags = ['-fsanitize=address,undefined', '-fno-omit-frame-pointer'] if sanitize else []
        subprocess.run([os.getenv('CC', 'cc'), '-O2', '-std=c11', *flags, '-I', CORE/'runtime',
                        unit, '-o', tmp/'loops'], check=True)
        data = ''.join(' '.join(map(str, args)) + '\n' for args in cases)
        rows = subprocess.check_output([tmp/'loops'], input=data, text=True).splitlines()
        references = 0
        for i, (args, row) in enumerate(zip(cases, rows, strict=True)):
            want = expected(*args)
            assert int(row) == want, (args, row, want)
            if i % 29 == 0:
                ref = json.loads(subprocess.check_output([NATIVE, 'reference', HERE/'loops.vive',
                                                         'loops', *map(str, args)]))
                assert ref == {'status': 'ok', 'result': want}, (args, ref, want)
                references += 1
    print(f'{len(cases)} native permutations and {references} reference cases passed')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--sanitize', action='store_true')
    main(parser.parse_args().sanitize)
