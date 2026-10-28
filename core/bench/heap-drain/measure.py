"""Compare full heap drain and recovery lifecycles with Rust 1.88."""
from functools import cache
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'owned-vector'))
from paired_lifecycle import compare

@cache
def model(n,mode):
    h=7
    if mode==0:return 33*h+n,n
    low,high=1,n
    for step in range({4:0,5:min(n,16),6:n//2}.get(mode,n)):
        if mode==2 or mode!=1 and step&1:
            v=low;low+=1
        else:
            v=high;high-=1
        h=(33*h+v)%(2**64)
    refill=n//2 if mode==7 else 0
    return (33*h+refill)%(2**64),n+refill

if __name__=='__main__':
    compare(HERE,{'drain_word':False,'drain_owner':True},range(8),model,'drain',808691,__doc__)
