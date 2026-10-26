"""Compare complete linked-list lifecycles with Rust LinkedList and C++ std::list."""
from collections import deque
from functools import cache
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]))
from bench.algorithms.measure import MASK
from bench.lifecycles import run_lifecycles

KINDS=('list_ends','list_transfer')


@cache
def digest(kind,n,mode):
    h=0
    def observe(item):
        nonlocal h
        h=((h*33+item[0])*33+item[1]) & MASK
    def payload(i):
        return [i,i^90]
    if kind=='list_ends':
        data=deque()
        def push(i):
            if i & mode:data.appendleft(payload(i))
            else:data.append(payload(i))
        for i in range(n):
            push(i)
        for i in range(n//2):
            observe(data.pop() if i%2 else data.popleft())
        for i in range(n,n+n//2):
            push(i)
        for value in reversed(data) if mode else data:
            observe(value)
            value[1]^=7
        for i in range(n):
            observe(data.pop() if (i%2)^mode else data.popleft())
    else:
        data=deque(map(payload,range(n)))
        at=n-n//4 if mode else n//4
        for _ in range(3):
            data.rotate(-at)
            if data:
                observe(data[0])
        for value in data:
            observe(value)
    return h


if __name__=='__main__':
    run_lifecycles(__doc__, HERE, KINDS, digest, lambda kind,n: n+n//2 if kind=='list_ends' else n)
