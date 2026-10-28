"""Measure complete heap construction, shared scans, clear/refill and reserve lifecycles."""
from functools import cache
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"owned-vector"))
from paired_lifecycle import compare

MASK=2**64-1


@cache
def model(n, mode):
    first=n//2 if mode in (4,5) else 0 if mode==7 else n
    tag=lambda i: (i*2654435761+97)&MASK
    heap=[tag(i) for i in range(first)]
    h=7
    if mode in (1,7):h=(h*33+sum(heap))&MASK
    if mode in (2,3):heap.clear()
    extra=n if mode in (3,7) else n-first if mode in (4,5) else 0
    h=(h*33+len(heap))&MASK
    heap.extend(tag(i) for i in range(first,first+extra))
    for value in sorted(heap,reverse=True):h=(h*33+value)&MASK
    return h,first+extra


if __name__=="__main__":
    compare(HERE,{"heap_word":False,"heap_owner":True},range(8),model,"heap",807611,__doc__,
            storage_counts=lambda n,m:(1,int(m in (4,5))))
