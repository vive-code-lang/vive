"""Time borrowed structural searches over whole vectors and 65-key windows."""
from bisect import bisect_left,bisect_right
from functools import cache
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]))
from bench.algorithms.measure import MASK
from bench.lifecycles import run_lifecycles


@cache
def digest(kind,n,mode):
    data=[2*(i//3) for i in range(n)]
    queries=[key+i%2 for i,key in enumerate(data)]
    h=0
    idx=109%n if n and mode%2 else 0
    for i in range(n):
        q=queries[idx]
        start,end=(0,n) if mode<2 else (max(0,idx-32),min(n,idx+33))
        pos=(bisect_right if i%3==1 else bisect_left)(data,q,start,end)
        found=i%3==2 and pos<end and data[pos]==q
        h=((h*33+pos)*33+int(found))&MASK
        idx=(idx+(2654435761 if mode%2 else 1))%n
    return h


if __name__=='__main__':
    run_lifecycles(__doc__,HERE,('search_words','search_owners'),digest,
                   lambda k,n: 2*n if k=='search_owners' else 0,modes=range(4))
