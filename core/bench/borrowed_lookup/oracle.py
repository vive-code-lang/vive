"""Expected observations for the shared two-word map and set workloads."""
from functools import cache

from bench.algorithms.measure import MASK


@cache
def digest(kind,n,mode):
    idx=109%n if n and mode%2 else 0
    order=[]
    for _ in range(n):
        order.append(2*idx)
        idx=(idx+(2654435761 if mode%2 else 1))%n
    mapping=dict(zip(order,range(n)))
    hits=3 if mode<2 else 1
    h=0
    for i,k in enumerate(order):
        q=k+int(i%4>=hits)
        h=(h*33+int(q in mapping))&MASK
        if q in mapping:
            if kind=='borrowed_set' or i%2==0:
                h=((h*33+k)*33+(k^90))&MASK
            if kind=='borrowed_map':
                value=mapping[q]
                h=((h*33+value)*33+(value^90))&MASK
    return h
