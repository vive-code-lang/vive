"""Time checked HashSet replacement against Rust's standard HashSet over complete lifecycles."""
from functools import cache
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'owned-vector'))
from paired_lifecycle import compare

MASK=2**64-1


@cache
def model(n,mode):
    keys={2*i for i in range(n)}
    h=7
    if mode:
        for i in range(n):
            tag={1:2*i,2:2*(i*4099 & (n-1)),4:2*i+(i&1),5:0}.get(mode,2*i+1)
            h=(h*33+(tag in keys)) & MASK
            keys.add(tag)
    return (h*33+len(keys))&MASK, n*(2 if mode else 1)


def storage(_n,mode,arm):
    growth = int(mode == 6)
    if arm == "vive":
        # Dense growth allocates a new directory and resizes the key slots.
        return 2 + growth, growth
    return 1 + growth, 0


if __name__=="__main__":
    compare(HERE,{"replace_word":False,"replace_owner":True},range(7),model,
            "replace",808327,__doc__,storage_counts=storage)
