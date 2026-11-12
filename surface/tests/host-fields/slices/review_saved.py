#!/usr/bin/env python3
"""Inspect retained host-slice observations; execute no compiler or target."""
import argparse
import importlib.util
import json
from pathlib import Path

spec = importlib.util.spec_from_file_location(
    'host_field_saved_review', Path(__file__).resolve().parent.parent / 'review_saved.py')
parent = importlib.util.module_from_spec(spec)
spec.loader.exec_module(parent)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path)
    parser.add_argument('--packet', type=Path, default=Path(__file__).resolve().parent)
    args = parser.parse_args()
    print(json.dumps(parent.review(args.directory, args.packet, unit_counts=(15, 10)), indent=2))
