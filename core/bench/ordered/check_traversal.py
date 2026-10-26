"""Check inclusive/exclusive cursors, resident value edits, set pops and overlapping copies."""
import argparse
from bisect import bisect_left, bisect_right
from collections import deque
from itertools import product
import json
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
NATIVE = CORE / '.lake/build/bin/nativeC'
SOURCE = HERE / 'traversal.vive'
MASK = 2**64 - 1


def mix(h, *values):
    for value in values:
        h = (h * 257 + value) & MASK
    return h


def traversals():
    for n in (0, 1, 4, 9, 10, 19, 44, 120, 257, 1000):
        keys = [1, *range(2, n*2, 2)] if n else []
        for query in sorted({*range(min(32, 2*n+3)), n, n+1, 2*n-2 if n else 0, 2*n, MASK}):
            for mode, limit in product(range(6), (0, 1, 5, n+1)):
                if mode < 3:
                    at = (bisect_left(keys, query), bisect_right(keys, query), 0)[mode]
                    selected = keys[at:at+limit]
                else:
                    end = (bisect_right(keys, query), bisect_left(keys, query), len(keys))[mode-3]
                    selected = keys[max(0,end-limit):end][::-1]
                values = {k: (0 if k == 1 else k) ^ 90 for k in keys}
                h = 7
                for k in selected:
                    h = mix(h, k, values[k], (k >= query) + (k > query))
                    values[k] += 19
                yield (0, n, query, mode, limit), mix(h, n, *(values[k] for k in keys))


def sets():
    for n, mode in product((0, 1, 9, 10, 20, 46, 91, 257, 1000), range(3)):
        h = mix(3, *(2*i for i in range(n) if i % 4 == 1))
        keys = deque(2*i for i in range(n) if i % 4 != 1)
        h = mix(h, len(keys))
        ascending = list(keys)
        h = mix(h, *ascending, *reversed(ascending))
        h = mix(h, *[k for k in reversed(ascending) if k <= n][:5])
        h = mix(h, *[k for k in reversed(ascending) if k < n][:5])
        h = mix(h, *[k for k in ascending if k > n][:5])
        left = True
        while keys:
            h = mix(h, keys.popleft() if left else keys.pop())
            left = not left
        yield (1, n, mode, 0, 0), h


def copies():
    for src, dst, count in product((*range(9), MASK), repeat=3):
        data = list(range(5, 12))
        ok = src + count <= len(data) and dst + count <= len(data)
        if ok:
            data[dst:dst+count] = data[src:src+count]
        h = int(ok)
        for v in data:
            h = (h * 31 + v) & MASK
        yield (2, src, dst, count, 0), h


def main(sanitize):
    entries = ('traverse', 'set_trace', 'copy_trace')
    traces = [*traversals(), *sets(), *copies()]
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        files = []
        for name in entries:
            c = tmp / f'{name}.c'
            c.write_bytes(subprocess.check_output([NATIVE, 'export', SOURCE, name, f'vive_{name}']))
            files.append(c)
        flags = ['-fsanitize=address,undefined', '-fno-omit-frame-pointer'] if sanitize else []
        exe = tmp / 'traversal'
        subprocess.run([os.environ.get('CC', 'cc'), '-O2', *flags, '-I', CORE/'runtime',
                        HERE/'traversal_driver.c', *files, '-o', exe], check=True)
        inputs = ''.join(' '.join(map(str, args)) + '\n' for args, _ in traces)
        rows = subprocess.check_output([exe], input=inputs, text=True).splitlines()
        assert len(rows) == len(traces)
        for (args, expected), row in zip(traces, rows):
            assert row == f'1 {expected}', (args, expected, row)
        expected_by_args = dict(traces)
        for args in [(0,0,0,2,1), (0,10,7,0,5), (0,19,12,1,1), (0,19,12,4,5), (0,19,12,5,20),
                     (1,10,2,0,0), (2,1,0,4,0), (2,0,1,4,0), (2,1,5,4,0)]:
            expected = expected_by_args[args]
            op, *inputs = args
            inputs = inputs[:(4,2,3)[op]]
            result = json.loads(subprocess.check_output([NATIVE,'reference',SOURCE,entries[op],*map(str,inputs)]))
            assert result == {'status':'ok','result':expected}, (args, expected, result)
    totals = [sum(args[0] == op for args, _ in traces) for op in range(3)]
    print(f'{totals[0]} cursor traces, {totals[1]} ordered-set histories and {totals[2]} copy-within ranges match')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--sanitize', action='store_true')
    main(parser.parse_args().sanitize)
