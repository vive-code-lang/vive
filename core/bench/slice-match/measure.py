"""Measure complete construction, scan, slice query and destruction with matched resident layouts."""
from functools import cache
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent/"owned-vector"))
from paired_lifecycle import compare

MASK = 2**64 - 1


def dimensions(n, mode):
    if mode == 1:
        return 1, n-1
    if mode == 3:
        return n//2, n-n//2
    return (n//2 if mode in (2,4,5) else 0), 0


@cache
def model(n, mode):
    k, base = dimensions(n, mode)
    key = lambda i: (i*33+7) & MASK
    data = [0 if mode == 7 and i+1 == n else key(i) for i in range(n)]
    pat = [key(base+i) ^ (1024 if mode == 4 and i+1 == k else 0) for i in range(k)]
    if mode == 0:
        h = 7
    elif mode == 1:
        h = 13 + (pat[0] in data)
    elif mode in (2,4):
        h = 13 + (data[:k] == pat)
    elif mode == 3:
        h = 13 + (data[n-k:] == pat)
    elif mode == 5:
        h = 97+n-k if data[:k] == pat else 47
    else:
        h = 13 + all(a <= b for a,b in zip(data, data[1:]))
    return (33*sum(data)+h) & MASK, n+k


if __name__ == "__main__":
    compare(HERE, {"match_word":False, "match_owner":True}, range(8), model, "match", 807787,
            __doc__, storage_counts=lambda n,m,_arm:(int(n>0)+int(dimensions(n,m)[0]>0),0),
            small_backings=lambda kind,n,m:int(dimensions(n,m)[0]*(16 if kind=="match_owner" else 8)==16))
