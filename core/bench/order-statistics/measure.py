"""Compare in-place order statistics for scalar words and independently owning keys."""
from functools import cache
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]))
from bench.algorithms.measure import MASK
from bench.lifecycles import run_lifecycles

KINDS=('sort_words','select_words','sort_owners','select_owners')


@cache
def digest(kind,n,mode):
    def rank(i):
        x=i*11400714819323198485 & MASK
        x ^= x >> 27
        return (x,(x>>48)&31,i,n-i-1)[mode]
    keys=sorted(map(rank,range(n)))
    scores=[((x*257+(x^90)) & MASK) if kind.endswith('_owners') else x for x in keys]
    h=0
    if kind.startswith('sort'):
        for x in reversed(scores):
            h=(h*33+x) & MASK
        parts=(0,0,0,0,0)
    else:
        middle=n//2
        lo=scores[:middle]
        hi=scores[middle+1:]
        def xor(xs):
            value=0
            for x in xs:
                value ^= x
            return value
        parts=(sum(lo),xor(lo),scores[middle] if n else 0,sum(hi),xor(hi))
    for v in parts:
        h=(h*33+v) & MASK
    return h


if __name__=='__main__':
    run_lifecycles(__doc__,HERE,KINDS,digest,lambda kind,n: n if kind.endswith('_owners') else 0,modes=range(4))
