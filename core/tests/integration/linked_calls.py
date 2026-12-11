"""Replay the linked-call clients with the built Core tools."""
from pathlib import Path
import sys

if __name__ == "__main__":
    sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
    from core.tests.run import run_clients, select

    sys.exit(run_clients(select(["core-linked-calls"], [__file__], None)))
