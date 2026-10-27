"""Measure shared and consuming iterator lifecycles against Rust LinkedList and C++ list."""
from collections import deque
from functools import cache
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]))
from bench.algorithms.measure import MASK
from bench.lifecycles import run_lifecycles


@cache
def digest(kind,n,mode):
    items=deque(range(n))
    items.rotate(-(n//4))
    h=7
    for _ in range(16 if mode in (2,3) else 1):
        visit=items.copy()
        count=0 if mode==0 else n//4 if mode in (5,6) else n
        for i in range(count):
            item=visit.pop() if mode>=3 and i%2 else visit.popleft()
            h=(((h*33+item)*33+(item^90))*33+len(visit)) & MASK
        if mode==6:
            while visit:
                item=visit.pop()
                h=(((h*33+item)*33+(item^90))*33+len(visit)) & MASK
    return h


if __name__=='__main__':
    run_lifecycles(__doc__,HERE,('list_iterate',),digest,lambda kind,n:n,modes=range(7))
