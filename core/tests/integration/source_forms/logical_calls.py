"""Run every logical call client. Use -k to select tests by name."""
from pathlib import Path
import unittest


def load_tests(loader, tests, pattern):
    clients = str(Path(__file__).with_suffix(""))
    return loader.discover(clients, pattern="*.py", top_level_dir=clients)


if __name__ == "__main__":
    unittest.main()
