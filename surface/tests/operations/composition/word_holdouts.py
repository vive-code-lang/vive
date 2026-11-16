#!/usr/bin/env python3
"""Replay the full-width internal branch-plan receiver at its source revision."""
import argparse
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0,str(ROOT))
from surface.tests.operations.historical import replay


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifacts', type=Path, required=True)
    parser.add_argument('--lake', type=Path, required=True)
    parser.add_argument('--core-tools-built-from', required=True)
    parser.add_argument('--ordering', action='store_true', help='use the frozen multi-word positional receiver')
    args = parser.parse_args()
    return replay(__file__,ROOT,args.core_tools_built_from,args.lake,args.artifacts)


if __name__=='__main__':
    raise SystemExit(main())
