"""Compare the sparse destructor's empty fast path with its original loop and Rust."""
import argparse
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"hash-storage"))
from measure import KINDS,MODES,model
from paired_lifecycle import compare_products

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for name in ("original","guarded","out"):p.add_argument("--"+name,type=Path,required=True)
    p.add_argument("--cpu",type=int,required=True)
    p.add_argument("--target-ms",type=int,default=175)
    a=p.parse_args()
    compare_products(a.out.resolve(),("original",a.original),("guarded",a.guarded),
                     KINDS,MODES,model,a.cpu,a.target_ms,809451,per_arm_time=True)
