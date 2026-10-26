"""Compare BTreeMap and BTreeSet shared lookup lifecycles with Rust and C++."""
from functools import cache
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]))
from bench.algorithms.measure import MASK
from bench.lifecycles import run_lifecycles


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


if __name__=='__main__':
    run_lifecycles(__doc__,HERE,('borrowed_map','borrowed_set'),digest,
                   lambda k,n: (3 if k=='borrowed_map' else 2)*n,modes=range(4))
