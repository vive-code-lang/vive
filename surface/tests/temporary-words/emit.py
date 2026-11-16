#!/usr/bin/env python3
"""Run the temporary-output, lazy-local or terminal-drop experiment from its Python revision."""
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT))
from surface.tests.fixtures.storage_replay import replay


if __name__ == '__main__':
    raise SystemExit(replay(__file__, sys.argv[1:], record_revision=True))
