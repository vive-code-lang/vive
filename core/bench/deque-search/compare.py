"""Compare logical indexing with either anchored-run access or the one-view search worker."""
import argparse
from pathlib import Path

from measure import model
from paired_lifecycle import compare_products


if __name__ == "__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--logical",type=Path,required=True)
    p.add_argument("--candidate",type=Path,required=True)
    p.add_argument("--variant",choices=("runs","hoisted"),default="hoisted")
    p.add_argument("--out",type=Path,required=True)
    p.add_argument("--cpu",type=int,required=True)
    p.add_argument("--target-ms",type=int,default=175)
    args=p.parse_args()
    compare_products(args.out,("logical",args.logical),(args.variant,args.candidate),
                     ("search_word","search_owner"),range(8),model,args.cpu,args.target_ms,
                     807451 if args.variant=="hoisted" else 807151)
