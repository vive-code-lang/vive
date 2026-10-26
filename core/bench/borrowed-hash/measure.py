"""Compare HashMap and HashSet shared lookup lifecycles with matched Rust and C++ hashing."""
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]))
from bench.borrowed_lookup.oracle import digest
from bench.lifecycles import run_lifecycles


if __name__=='__main__':
    run_lifecycles(__doc__,HERE,('borrowed_map','borrowed_set'),digest,
                   lambda k,n: (3 if k=='borrowed_map' else 2)*n,modes=range(4))
