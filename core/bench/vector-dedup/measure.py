"""Compare in-place adjacent deduplication on words and separately owned pairs."""
from functools import cache
from itertools import groupby
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from bench.algorithms.measure import MASK
from bench.lifecycles import run_lifecycles


@cache
def digest(kind, n, mode):
    ranks = ((i, i // 8, 0, i % 2)[mode] for i in range(n))
    keep = [rank for rank, _ in groupby(ranks)]
    h = len(keep)
    for rank in reversed(keep):
        h = (h * 33 + rank) & MASK
        if kind == 'dedup_owners':
            h = (h * 33 + (rank ^ 90)) & MASK
    return h


if __name__ == '__main__':
    run_lifecycles(__doc__, HERE, ('dedup_words','dedup_owners'), digest,
                   lambda kind,n: n if kind == 'dedup_owners' else 0, modes=range(4))
