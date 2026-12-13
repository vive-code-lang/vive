"""Measure a double-ended range drain with and without deque construction and destruction."""
from pathlib import Path
import sys
import client

sys.path.insert(0, str(client.CORE.parent))
from core.bench.deque_regions import profile

if __name__ == "__main__":
    profile(*map(Path, sys.argv[1:]), client, entry="drained", export="vive_drain",
            worker="drain_range", region="xatu_drain")
