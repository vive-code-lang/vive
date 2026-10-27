from importlib import import_module
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2]))
from bench.reconcile_lifecycles import reconcile

reconcile(HERE, [(k, m) for k in ("iter_words", "iter_owners") for m in range(5)],
          ("vive", "rust", "cpp"), 4, import_module("bench.vector-iteration.measure").digest,
          lambda k, n, m: n if k == "iter_owners" else 0, target_ms=360)
