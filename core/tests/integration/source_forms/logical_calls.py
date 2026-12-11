"""Run logical call clients in parallel. Use -k to select tests by name."""
from pathlib import Path
import sys
import unittest


def load_tests(loader, tests, pattern):
    clients = str(Path(__file__).with_suffix(""))
    return loader.discover(clients, pattern="*.py", top_level_dir=clients)


if __name__ == "__main__":
    if len(sys.argv) == 1:
        sys.path.insert(0, str(Path(__file__).resolve().parents[4]))
        from core.tests.run import run_clients, select

        sys.exit(run_clients(select(["core-source-forms"], [__file__], None)))
    unittest.main()
