"""Build, check and time complete ordered-map and ordered-set lifecycles."""
from functools import cache
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
sys.path.insert(0, str(CORE))
from bench.algorithms.measure import MASK
from bench.lifecycles import run_lifecycles

KINDS = ('ordered_map','ordered_set')


@cache
def digest(kind, n, mode):
    # Addition modulo n gives the affine permutation independently of the
    # workload's multiply-and-mask implementation. Timed sizes are powers of two.
    def order(size):
        if not mode:
            return list(range(size))
        keys = []
        k = 109 % size if size else 0
        for _ in range(size):
            keys.append(k)
            k = (k + 2654435761) % size
        assert len(set(keys)) == size
        return keys

    h = 0
    def fold(*values):
        nonlocal h
        for x in values:
            h = (h*33+x) & MASK
    keys = order(n)
    data = {key:[i, i^90] for i,key in enumerate(keys)}
    for i,key in enumerate(keys[:n//2]):
        fold(key)
        if kind == 'ordered_map':
            fold(n+i, (n+i)^90)
    for i,key in enumerate(keys):
        fold(int((key + (i & 1)*n) in data))
    if kind == 'ordered_map':
        for start, length in [*((k,16) for k in keys[::127]), (0,n)]:
            for k in range(start, min(n, start+length)):
                value = data[k]
                fold(k, *value)
                value[1] ^= 7
    removed = [2*k for k in order(n//2)]
    remaining = sorted(set(keys).difference(removed))
    for key in [*removed, *remaining]:
        value = data.pop(key)
        fold(key)
        if kind == 'ordered_map':
            fold(*value)
    assert not data
    return h


if __name__ == '__main__':
    run_lifecycles(__doc__, HERE, KINDS, digest, lambda kind,n: n+n//2 if kind=='ordered_map' else None)
