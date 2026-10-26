"""Compare two checked Vive representations and Rust/C++ FIFO lifecycles."""
from functools import cache
from pathlib import Path
import shutil
import sys
import tempfile

HERE=Path(__file__).resolve().parent
CORE=HERE.parents[1]
sys.path.insert(0,str(CORE))
from bench.algorithms.measure import MASK
from bench.lifecycles import compare_lifecycles, comparison_args

@cache
def digest(kind,n,mode):
    seen=n//4 if mode==3 else n
    h=0
    for i in range(seen):
        h=(h*33+i)&MASK
        if kind=="fifo_owners":
            h=(h*33+(i^90))&MASK
    return (h*33+seen)&MASK

if __name__=="__main__":
    args=comparison_args(__doc__)
    with tempfile.TemporaryDirectory() as d:
        root=Path(d)
        (root/"std").symlink_to(args.previous_core.resolve()/"std",target_is_directory=True)
        client=root/"bench/compare-fifo";client.mkdir(parents=True)
        for f in ("pattern.vive","fifo_words.vive","fifo_owners.vive"):
            shutil.copy2(HERE/f,client/f)
        shutil.copy2(HERE/"deque-api.vive",client/"api.vive")
        workloads=[(k,HERE,"controls",range(4),client/f"{k}.vive") for k in ("fifo_words","fifo_owners")]
        compare_lifecycles(args,CORE,workloads,digest,lambda k,n: n if k=="fifo_owners" else None,comparison="ring")
