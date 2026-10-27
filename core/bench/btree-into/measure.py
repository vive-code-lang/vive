"""Measure complete construction, consuming traversal and destruction of ordered trees."""
from functools import cache
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from bench.lifecycles import run_lifecycles
from check import MASK, oracle


@cache
def digest(kind, n, mode):
    if mode == 0:
        return 0
    pattern = MASK if mode == 2 else 0xaaaaaaaaaaaaaaaa if mode >= 3 else 0
    limit = n//4 if mode == 4 else n+1
    return oracle(kind.removesuffix('_into'), n, int(mode==5), pattern, limit, 0)[0]


if __name__ == '__main__':
    run_lifecycles(__doc__, HERE, ('map_into','set_into'), digest, lambda kind,n: None, modes=range(6))
