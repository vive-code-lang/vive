"""Measure strict hash-set algebra on independent two-word owning keys."""
from functools import cache
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]))
from bench.algorithms.measure import MASK
from bench.lifecycles import run_lifecycles


@cache
def digest(kind,n,mode):
    offset = n-n//8 if mode & 4 else n//8
    a,b = set(range(n)),set(range(offset,offset+n))
    output = (a | b,a & b,a-b,a ^ b)[mode & 3]
    total = bits = 0
    for k in output:
        score = (k*257+(k ^ 90)) & MASK
        total += score
        bits ^= score
    return ((total*33 + bits)*33 + len(output)) & MASK


if __name__ == '__main__':
    run_lifecycles(__doc__,HERE,('algebra_owners',),digest,lambda kind,n: 2*n,modes=range(8))
