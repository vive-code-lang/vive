"""Compare mutable full, value-only and bounded ordered-map walks."""
from pathlib import Path
import sys

from bulk_perf import build

shapes = {name+"-"+str(n)+"-"+str(limit):(n,limit,api)
          for name,api in (("pairs",0),("values",1),("range",2))
          for n,limit in ((0,0),(4096,1),(4096,4097),(65536,65537))}
def digest(n,limit,api,mixed):
    values=[2*i+11 for i in range(n)]
    lo,hi=(0,n) if api!=2 else ((n//2+1)//2,(n+n//2+1)//2)
    h=7
    mask=(1<<64)-1
    for i in range(min(limit,hi-lo)):
        if mixed and i%2:
            hi-=1
            at=hi
        else:
            at=lo
            lo+=1
        values[at]+=i+7
        h=(h*33+values[at])&mask
    for i,v in enumerate(values):h=((h*33+2*i)*33+v)&mask
    return h

if __name__=="__main__":
    issuer,out=map(Path,sys.argv[1:])
    build(issuer,out,"mutate",shapes,digest,"ordered-mutate",21473,
          "Open a mutable ordered-map iterator, edit a prefix or the whole range and close it. Construction and full ordered readback are outside the interval.",
          families=("forward","mixed"))
