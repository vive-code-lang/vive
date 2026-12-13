"""Profile the same retention region separately from deque construction and destruction."""
from pathlib import Path
import sys
import client

sys.path.insert(0, str(client.CORE.parent))
from core.bench.deque_regions import profile

if __name__ == "__main__":
    profile(*map(Path, sys.argv[1:]), client, entry="retained", export="vive_retained",
            worker="filter_trace", region="xatu_filter")
