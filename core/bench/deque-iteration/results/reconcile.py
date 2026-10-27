from importlib import import_module
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[2]))
from bench.reconcile_lifecycles import reconcile

reconcile(HERE, [(k,m) for k in ("ring_words","ring_owners") for m in range(6)],
          ("vive","rust","cpp"), 4, import_module("bench.deque-iteration.measure").digest,
          lambda k,n,m: n if k == "ring_owners" else 0, target_ms=360)
