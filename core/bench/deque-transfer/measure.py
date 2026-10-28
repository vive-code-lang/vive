"""Measure full public Vive and Rust VecDeque lifecycles on independently wrapped rings."""
from functools import cache
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent / "owned-vector"))
from paired_lifecycle import compare

MASK = (1 << 64) - 1


@cache
def model(n, mode):
    def contents(count, start, front):
        items=[((start+i)*2654435761+97)&MASK for i in range(count)]
        return items[:front][::-1]+items[front:]

    an = n//2 if mode in (1,2,3) else n//8 if mode==4 else n//2-n//8 if mode==8 else n
    bn = n-an if 1<=mode<=4 else 0
    a,b = contents(an,0,an//4),contents(bn,an,bn-bn//4)
    if 2<=mode<=4:
        a.extend(b)
        b=[]
    elif 5<=mode<=7:
        cut={5:n//2,6:0,7:n}[mode]
        a,b=a[:cut],a[cut:]
    elif mode==8:
        a.extend(contents(n-an,an,0))
    h=7
    for q in (b,a):
        h=(h*33+len(q))&MASK
        for item in q:
            h=(h*33+item)&MASK
    return h,n


def storage_counts(n, mode, _arm):
    if mode in (1,2,3,4):
        return 2, int(mode in (3,4))
    if mode in (5,6):
        return 2,0
    if mode==9:
        return 1,(n-1).bit_length()-2
    return 1,int(mode==8)


if __name__ == "__main__":
    compare(HERE, {"ring_word":False,"ring_owner":True}, range(10), model,
            "ring", 736219, __doc__, storage_counts=storage_counts)
