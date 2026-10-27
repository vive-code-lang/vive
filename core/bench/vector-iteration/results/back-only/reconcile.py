from importlib import import_module
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[3]))
from bench.reconcile_lifecycles import reconcile

reconcile(HERE, [("iter_words", 1)], ("vive", "previous", "rust", "cpp"), 4,
          import_module("bench.vector-iteration.measure").digest, lambda k,n,m: 0, target_ms=360)
